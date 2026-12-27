// Chisel 6.7 exposes the underlying elaboration only within package chisel3.
// Keep that dependency confined to this adapter, pinned by maven.lock.
package chisel3

import java.io.{BufferedOutputStream, OutputStream}
import java.util.ArrayDeque
import java.util.concurrent.{Callable, Executors, Future, TimeUnit}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import chisel3.internal.firrtl.Converter
import _root_.firrtl.{ir => f, CDefMemory, CDefMPort, MInfer, MRead, MWrite, MReadWrite}

/** Stream one in-memory module at a time to the direct CIRCT builder.
  * FCB1 uses big-endian 32-bit sizes, byte tags and length-prefixed UTF-8.
  * Each module body is byte-counted so a consumer can build modules in parallel.
  */
object DirectEvents {
  def write(elaborated: ElaboratedCircuit, annotations: String, path: Path): Unit = {
    val circuit = elaborated._circuit
    require(circuit.typeAliases.isEmpty && circuit.layers.isEmpty && circuit.options.isEmpty,
      "Direct mode requires an unlayered circuit without aliases or options")
    val out = new BufferedOutputStream(Files.newOutputStream(path), 1 << 16)
    val workers = 8
    val pool = Executors.newFixedThreadPool(workers)
    try {
      val header = new Encoder
      header.int(0x46434231) // FCB1
      header.string(circuit.name)
      header.string(annotations)
      header.int(circuit.components.size)
      header.emit(out)

      // Each task owns its buffer. Join in source order to keep module
      // dependencies and the resulting SystemVerilog deterministic.
      val jobs = new ArrayDeque[Future[Encoder]](workers)
      circuit.components.foreach { component =>
        if (jobs.size() == workers) jobs.removeFirst().get().emit(out)
        jobs.addLast(pool.submit(new Callable[Encoder] {
          def call(): Encoder = {
            val encoder = new Encoder
            encoder.module(Converter.convert(component, Nil))
            encoder
          }
        }))
      }
      while (!jobs.isEmpty) jobs.removeFirst().get().emit(out)
    } finally {
      pool.shutdownNow()
      try pool.awaitTermination(1, TimeUnit.MINUTES)
      finally out.close()
    }
  }

  private final class Encoder {
    private var data = new Array[Byte](4096)
    private var pos = 0
    def emit(out: OutputStream): Unit = out.write(data, 0, pos)

    private def reserve(n: Int): Unit = {
      if (n > data.length - pos) {
        data = java.util.Arrays.copyOf(data, math.max(Math.addExact(pos, n), data.length * 2))
      }
    }
    private def tag(n: Int): Unit = {
      reserve(1)
      data(pos) = n.toByte
      pos += 1
    }
    private def flag(value: Boolean): Unit = tag(if (value) 1 else 0)
    private def intAt(offset: Int, n: Int): Unit = {
      data(offset) = (n >>> 24).toByte
      data(offset + 1) = (n >>> 16).toByte
      data(offset + 2) = (n >>> 8).toByte
      data(offset + 3) = n.toByte
    }
    def int(n: Int): Unit = {
      reserve(4)
      intAt(pos, n)
      pos += 4
    }
    private def number(n: BigInt): Unit = int(n.bigInteger.intValueExact())
    def string(s: String): Unit = {
      val bytes = s.getBytes(UTF_8)
      int(bytes.length)
      reserve(bytes.length)
      System.arraycopy(bytes, 0, data, pos, bytes.length)
      pos += bytes.length
    }
    private def unsupported(x: AnyRef): Nothing =
      throw new IllegalArgumentException("Direct mode cannot encode " + x.getClass.getName)

    private def width(w: f.Width): Unit = w match {
      case v: f.IntWidth => number(v.width)
      case f.UnknownWidth => int(-1)
      case _ => unsupported(w)
    }

    private def typ(t: f.Type): Unit = t match {
      case f.UIntType(w) => tag(1); width(w)
      case f.SIntType(w) => tag(2); width(w)
      case f.ClockType => tag(3)
      case f.ResetType => tag(4)
      case f.AsyncResetType => tag(5)
      case f.BundleType(fields) =>
        tag(6)
        int(fields.size)
        fields.foreach { field =>
          string(field.name)
          flag(field.flip == f.Flip)
          typ(field.tpe)
        }
      case f.VectorType(element, size) => tag(7); int(size); typ(element)
      case f.AnalogType(w) => tag(8); width(w)
      case f.ConstType(underlying) => tag(9); typ(underlying)
      case _ => unsupported(t)
    }

    private def expr(x: f.Expression): Unit = x match {
      case f.Reference(name, _) => tag(1); string(name)
      case f.SubField(base, field, _) => tag(2); expr(base); string(field)
      case f.SubIndex(base, index, _) => tag(3); expr(base); int(index)
      case f.SubAccess(base, index, _) => tag(4); expr(base); expr(index)
      case f.UIntLiteral(value, w) => tag(5); width(w); string(value.toString)
      case f.SIntLiteral(value, w) => tag(6); width(w); string(value.toString)
      case f.Mux(sel, a, b, _) => tag(7); expr(sel); expr(a); expr(b)
      case f.DoPrim(op, args, consts, _) =>
        tag(8)
        string(op.toString)
        int(args.size)
        args.foreach(expr)
        int(consts.size)
        consts.foreach(number)
      case _ => unsupported(x)
    }

    private def branch(s: f.Statement): Unit = s match {
      case f.Block(stmts) => int(stmts.size); stmts.foreach(stmt)
      case f.EmptyStmt => int(0)
      case _ => int(1); stmt(s)
    }

    private def stmt(s: f.Statement): Unit = s match {
      case f.DefWire(_, name, t) => tag(1); string(name); typ(t)
      case f.DefRegister(_, name, t, clk) => tag(2); string(name); typ(t); expr(clk)
      case f.DefRegisterWithReset(_, name, t, clk, reset, init) =>
        tag(3); string(name); typ(t); expr(clk); expr(reset); expr(init)
      case f.DefInstance(_, name, module, _) => tag(4); string(name); string(module)
      case f.DefNode(_, name, rhs) => tag(5); string(name); expr(rhs)
      case f.Connect(_, lhs, rhs) => tag(6); expr(lhs); expr(rhs)
      case f.IsInvalid(_, x) => tag(7); expr(x)
      case f.Conditionally(_, pred, yes, no) => tag(8); expr(pred); branch(yes); branch(no)
      case CDefMemory(_, name, t, size, seq, ruw) =>
        tag(9); string(name); typ(t); number(size)
        flag(seq)
        tag(ruw.id)
      case CDefMPort(_, name, _, mem, args, dir) =>
        tag(10); string(name); string(mem)
        tag(dir match {
          case MInfer => 0
          case MRead => 1
          case MWrite => 2
          case MReadWrite => 3
          case _ => unsupported(dir)
        })
        require(args.size == 2)
        args.foreach(expr)
      case p: f.Print =>
        tag(11); string(p.name); expr(p.clk); expr(p.en); string(p.string.string)
        int(p.args.size)
        p.args.foreach(expr)
      case p: f.Stop =>
        tag(12); string(p.name); expr(p.clk); expr(p.en); int(p.ret)
      case p: f.Verification =>
        tag(13); string(p.name); string(p.op.toString); expr(p.clk); expr(p.pred); expr(p.en)
        string(p.msg.string)
      case f.EmptyStmt => tag(14)
      case _ => unsupported(s)
    }

    private def parameters(name: String, params: Seq[f.Param]): Unit = {
      string(name)
      int(params.size)
      params.foreach { p =>
        string(p.name)
        p match {
          case f.IntParam(_, value) => tag(1); string(value.toString)
          case f.StringParam(_, value) => tag(2); string(value.string)
          case f.RawStringParam(_, value) => tag(3); string(value)
          case f.DoubleParam(_, value) => tag(4); string(value.toString)
        }
      }
    }

    def module(m: f.DefModule): Unit = {
      tag(m match {
        case _: f.Module => 1
        case _: f.ExtModule => 2
        case _: f.IntModule => 3
        case _ => unsupported(m)
      })
      string(m.name)
      int(m.ports.size)
      m.ports.foreach { p =>
        string(p.name)
        flag(p.direction == f.Output)
        typ(p.tpe)
      }
      m match {
        case mod: f.Module =>
          val start = pos
          int(0)
          mod.body match {
            case f.Block(stmts) => stmts.foreach(stmt)
            case other => stmt(other)
          }
          intAt(start, pos - start - 4)
        case ext: f.ExtModule => parameters(ext.defname, ext.params)
        case intr: f.IntModule => parameters(intr.intrinsic, intr.params)
        case _ => unsupported(m)
      }
    }
  }
}
