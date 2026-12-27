// One-time migration tool. The pinned Chisel elaborator keeps its command
// stream package-private, so this adapter must live in package chisel3.
package chisel3

import chisel3.experimental.{SourceInfo, SourceLine}
import chisel3.internal.firrtl.{Converter, ir}
import _root_.firrtl.{ir => f}
import java.nio.file.{Files, Path}
import scala.collection.mutable

object Extract {
  private def site(info: SourceInfo): String = info match {
    case SourceLine(file, line, col) => s"$file $line:$col"
    case _ => ""
  }

  private def bit(flag: Boolean): Int = if (flag) 1 else 0

  private def scalar(name: String, w: f.Width): ujson.Value = w match {
    case width: f.IntWidth => name + width.width.toString
    case f.UnknownWidth => name
    case _ => unsupported(w)
  }

  private def typ(t: f.Type): ujson.Value = t match {
    case f.UIntType(w) => scalar("U", w)
    case f.SIntType(w) => scalar("S", w)
    case f.ClockType => "Clock"
    case f.ResetType => "Reset"
    case f.AsyncResetType => "AsyncReset"
    case f.VectorType(element, size) => ujson.Arr(size, typ(element))
    case f.BundleType(fields) => ujson.Arr.from(fields.map { field =>
      ujson.Arr(field.name, bit(field.flip == f.Flip), typ(field.tpe))
    })
    case _ => unsupported(t)
  }

  private def unsupported(x: AnyRef): Nothing =
    throw new IllegalArgumentException("Unsupported reference construct " + x.getClass.getName)

  private def expr(a: ir.Arg, m: ir.Component): String = {
    def sub(a: ir.Arg): String = expr(a, m)
    a match {
      case ir.Node(id) => sub(id.getRef)
      case ir.Ref(name) => name
      case ir.Slot(base, field) => s"${sub(base)}.$field"
      case ir.OpaqueSlot(base) => sub(base)
      case ir.LitIndex(base, index) => s"${sub(base)}[$index]"
      case ir.Index(base, index) => s"${sub(base)}[${sub(index)}]"
      case ir.ModuleIO(module, name) =>
        if (module eq m.id) name else s"${module.getRef.name}.$name"
      case ir.ModuleCloneIO(module, name) =>
        require(module ne m.id)
        name
      case lit: ir.ULit => s"${lit.n}.U(${lit.width.get}.W)"
      case lit: ir.SLit => s"(${lit.n}).S(${lit.width.get}.W)"
      case ir.ILit(value) => value.toString
      case _ => unsupported(a)
    }
  }

  private class Migration {
    private val types = mutable.LinkedHashMap.empty[f.Type, String]
    private val names = mutable.LinkedHashMap.empty[f.BundleType, String]
    private val identifier = "[A-Za-z][A-Za-z0-9_]*".r
    def typeTable: ujson.Value = ujson.Obj.from(types.iterator.map { case (t, name) => name -> typ(t) })
    def nameTable: ujson.Value = ujson.Arr.from(names.iterator.map { case (t, name) =>
      ujson.Arr(typ(t), name)
    })

    // Follow the converted type alongside its Chisel data object so nested
    // fields retain their resolved port directions, flips and element widths.
    private def remember(data: Data, t: f.Type): Unit = (data, t) match {
      case (record: Record, _) if record._isOpaqueType =>
        remember(record._elements.head._2, t)
      case (record: Record, bundle: f.BundleType) =>
        val name = record.getClass.getSimpleName
        if (identifier.matches(name) && name != "Bundle" && name != "Record")
          names.getOrElseUpdate(bundle, name)
        // Chisel's converter reverses Record declaration order.
        val elements = record._elements.toIndexedSeq.reverse
        require(elements.size == bundle.fields.size)
        elements.iterator.zip(bundle.fields.iterator).foreach { case ((_, child), field) =>
          remember(child, field.tpe)
        }
      case (vector: Vec[_], f.VectorType(elem, _)) => remember(vector.sample_element, elem)
      case _ => ()
    }

    private def typeName(data: Data, cmd: ir.Command): String = {
      val t = Converter.extractType(data, cmd.sourceInfo)
      remember(data, t)
      types.getOrElseUpdate(t, s"T_${types.size}")
    }

    private def commands(m: ir.DefModule): ujson.Arr = {
      val rows = ujson.Arr()
      val it = (m.commands.iterator ++ m.secretCommands.iterator).buffered
      def e(a: ir.Arg): String = expr(a, m)
      def emit(c: ir.Command, code: String): Unit = {
        rows.value += ujson.Arr(site(c.sourceInfo), code)
      }
      while (it.hasNext) {
        val c = it.next()
        def t(d: Data): String = typeName(d, c)
        def define(d: ir.Definition, rhs: String): Unit = emit(c, s"val ${d.name} = $rhs")
        c match {
          case d: ir.DefPrim[_] => define(d, d.args.iterator.map(e).mkString(d.op.name + "(", ", ", ")"))
          case d: ir.DefWire => define(d, s"Wire(${t(d.id)})")
          case d: ir.DefReg => define(d, s"Reg(${t(d.id)}, ${e(d.clock)})")
          case d: ir.DefRegInit =>
            define(d, s"RegInit(${t(d.id)}, ${e(d.clock)}, ${e(d.reset)}, ${e(d.init)})")
          case d: ir.DefInstance => define(d, s"Module(${d.id.name})")
          case d: ir.DefMemory => define(d, s"Mem(${d.size}, ${t(d.t)})")
          case d: ir.DefSeqMemory =>
            require(d.readUnderWrite == f.ReadUnderWrite.Undefined)
            define(d, s"SyncReadMem(${d.size}, ${t(d.t)})")
          case d: ir.DefMemPort[_] =>
            define(d, s"memPort(${d.source.fullName(m)}, ${d.dir}, ${e(d.index)}, ${e(d.clock)})")
          case ir.Connect(_, dst, src) => emit(c, s"${e(dst)} := ${e(src)}")
          case ir.DefInvalid(_, dst) => emit(c, s"${e(dst)} := DontCare")
          case ir.WhenBegin(_, pred) => emit(c, s"when (${e(pred)}) {")
          // Chisel flattens elsewhen chains. The terminal command records
          // how many enclosing branches it must close.
          case ir.WhenEnd(_, depth, _) =>
            if (it.headOption.exists(_.isInstanceOf[ir.AltBegin])) emit(it.next(), "} else {")
            else (0 to depth).foreach(_ => emit(c, "}"))
          case ir.OtherwiseEnd(_, depth) => (0 until depth).foreach(_ => emit(c, "}"))
          case d: ir.Printf =>
            val (fmt, args) = Converter.unpack(d.pable, m)
            val fields = Iterator(e(d.clock), ujson.write(ujson.Str(fmt))) ++ args.iterator.map(e)
            define(d, fields.mkString("printf(", ", ", ")"))
          case d: ir.Verification[_] =>
            val msg = ujson.write(ujson.Str(d.message))
            define(d, s"${d.op}(${e(d.clock)}, ${e(d.predicate)}, $msg)")
          case _ => unsupported(c)
        }
      }
      rows
    }

    def module(m: ir.Component): ujson.Value = {
      val direction = m match {
        case box: ir.DefBlackBox => box.topDir
        case _: ir.DefModule => SpecifiedDirection.Unspecified
        case _ => unsupported(m)
      }
      val ports = (m.ports.iterator ++ m.secretPorts.iterator).map { p =>
        val port = Converter.convert(p, Nil, direction)
        remember(p.id, port.tpe)
        ujson.Arr(port.name, bit(port.direction == f.Output), typ(port.tpe))
      }
      val ops = m match {
        case mod: ir.DefModule => commands(mod)
        case box: ir.DefBlackBox =>
          require(box.id.desiredName == "plusarg_reader")
          ujson.Arr()
        case _ => unsupported(m)
      }
      ujson.Obj("name" -> m.name, "base" -> m.id.desiredName, "site" -> site(m.id._getSourceLocator),
                "ports" -> ujson.Arr.from(ports), "ops" -> ops)
    }
  }

  def write(elaborated: ElaboratedCircuit, annotations: String, path: Path): Unit = {
    val circuit = elaborated._circuit
    require(circuit.typeAliases.isEmpty && circuit.layers.isEmpty && circuit.options.isEmpty)
    val migration = new Migration
    val writer = Files.newBufferedWriter(path)
    try {
      circuit.components.foreach { m =>
        writer.write(ujson.write(migration.module(m)))
        writer.newLine()
      }
    } finally writer.close()
    Files.writeString(path.resolveSibling("source.anno.json"), annotations)
    Files.writeString(path.resolveSibling("source.types.json"), ujson.write(migration.typeTable))
    Files.writeString(path.resolveSibling("source.names.json"), ujson.write(migration.nameTable))
  }
}
