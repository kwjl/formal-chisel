// Offline migration of the pinned Vexii plugin set to native Chisel source.
// Runs after width inference and naming, before any Verilog is emitted.
package spinal.core.internals

import spinal.core._
import scala.collection.mutable
import java.io.{File, PrintWriter}

class Port extends PhaseMisc {
  def impl(pc: PhaseContext): Unit = {
    new File("port").mkdirs()
    val main = new PrintWriter("port/Main.nch")
    main.println("top "+pc.topLevel.definitionName)
    pc.topLevel.walkComponents { c =>
      main.println("include "+c.definitionName)
      val out = new PrintWriter("port/"+c.definitionName+".nch")
      try new ModulePort(c, out).generate() finally out.close()
    }
    main.close()
  }
}

class ModulePort(c: Component, out: PrintWriter) {
  var level = 0
  def emit(line: String): Unit = out.println("  "*level+line)
  def block(start: String)(body: => Unit): Unit = {
    emit(start+" {")
    level += 1
    body
    level -= 1
    emit("}")
  }
  def cond(e: String)(f: => Unit): Unit = block(s"when ($e)")(f)
  def lit(v: BigInt, w: Int) = s"$v.U($w.W)"
  def cat(xs: Seq[String]): String = {
    if (xs.size == 1) return xs.head
    val (l,r) = xs.splitAt(xs.size/2)
    s"cat(${cat(l)}, ${cat(r)})"
  }
  def bits(v: String, hi: Int, lo: Int) = s"bits($v, $hi, $lo)"
  def typ(b: BaseType) = if(b.getName() == "clk") "Clock" else "U"+b.getBitsWidth
  def ref(b: BaseType): String = {
    if(b.component == c) b.getName()
    else b.component.getName()+"."+b.getName()
  }
  val ports = mutable.LinkedHashMap[MemPortStatement,String]()
  val banks = mutable.Map[Mem[_],Int]().withDefaultValue(1)
  val inits = mutable.Map[BaseType,Expression]()
  val cuts = mutable.Map[BaseType,mutable.SortedSet[Int]]()
  def split(b: BaseType) = cuts.getOrElseUpdate(b,mutable.SortedSet(0,b.getBitsWidth))
  def parts(b: BaseType): Seq[(Int,Int,String)] = {
    val edges = split(b).toSeq
    val prefix = if (b.isOutput && (b.isReg || edges.size > 2)) "drive_" else ""
    edges.zip(edges.tail).map { case (l,h) =>
      (l,h,prefix+ref(b)+(if(edges.size==2) "" else "_at"+l))
    }
  }
  def width(x: Expression): Int = x match {
    case _ if x.getTypeObject == TypeBool => 1
    case x: WidthProvider => x.getWidth
    case x: InferableEnumEncodingImpl => x.getEncoding.getWidth(x.getDefinition)
    case _ => sys.error("Unknown width "+x)
  }
  private var index = 0
  private def local(v: String): String = {
    index += 1
    val name = "term_"+index
    emit(s"val $name = $v")
    name
  }
  def value(x: Expression): String = {
    val v = expand(x)
    if(v.length > 800 && v.last == ')' && !v.head.isDigit) local(v) else v
  }
  def expand(x: Expression): String = x match {
    case b: BaseType => ref(b)
    case l: Literal =>
      val w = width(l)
      lit(BigInt(l.getBitsStringOn(w,'0'),2),w)
    case t: BitVectorBitAccessFixed => bits(value(t.source),t.bitId,t.bitId)
    case t: BitVectorRangedAccessFixed => bits(value(t.source),t.hi,t.lo)
    case t: BitVectorBitAccessFloating =>
      bits(s"dshr(${value(t.source)}, ${value(t.bitId)})",0,0)
    case t: Resize =>
      val v = value(t.input)
      if(t.size <= width(t.input)) bits(v,t.size-1,0)
      else if(t.getTypeObject==TypeSInt) s"asUInt(pad(asSInt($v), ${t.size}))"
      else s"pad($v, ${t.size})"
    case t: BinaryMultiplexer =>
      s"mux(${value(t.cond)}, ${value(t.whenTrue)}, ${value(t.whenFalse)})"
    case t: Multiplexer =>
      def select(i: Int, bit: Int): String = {
        if(i >= t.inputs.size) value(t.inputs.last)
        else if(bit < 0) value(t.inputs(i))
        else s"mux(${bits(value(t.select),bit,bit)}, ${select(i+(1<<bit),bit-1)}, ${select(i,bit-1)})"
      }
      select(0,t.select.getWidth-1)
    case t: Operator.Bool.Repeat => cat(Seq.fill(t.count)(value(t.source)))
    case t: Operator.BitVector.Repeat => cat(Seq.fill(t.count)(value(t.source)))
    case t: UnaryOperator =>
      val op = t.getClass.getSimpleName.toLowerCase
      require(Set("not","orr","andr","xorr")(op),op)
      s"$op(${value(t.source)})"
    case t: ConstantOperator =>
      import Operator.BitVector._
      val v = value(t.source)
      t match {
        case s: ShiftRightByInt => s"shr($v, ${s.shift})"
        case s: ShiftLeftByInt => s"shl($v, ${s.shift})"
        case s: ShiftLeftByIntFixedWidth => bits(s"shl($v, ${s.shift})",width(s)-1,0)
        case s: ShiftRightByIntFixedWidth => s"pad(shr($v, ${s.shift}), ${width(s)})"
      }
    case t: BinaryOperator =>
      val l = value(t.left)
      val r = value(t.right)
      val signed = t.left.getTypeObject == TypeSInt
      val op = t.getClass.getSimpleName
      op match {
        case "And"|"Or"|"Xor"|"Cat"|"Mul"|"Add"|"Sub" =>
          val v = if(signed && op == "Mul") s"asUInt(mul(asSInt($l), asSInt($r)))"
                  else s"${op.toLowerCase}($l, $r)"
          if(op=="Add" || op=="Sub") bits(v,width(t)-1,0) else v
        case "Equal" => s"eq($l, $r)"
        case "NotEqual" => s"neq($l, $r)"
        case "Smaller"|"SmallerOrEqual" =>
          val cmp = if(op=="Smaller") "lt" else "leq"
          if(signed) s"$cmp(asSInt($l), asSInt($r))" else s"$cmp($l, $r)"
        case "ShiftRightByUInt" =>
          if(signed) s"asUInt(dshr(asSInt($l), $r))" else s"dshr($l, $r)"
        case "ShiftLeftByUInt" => s"dshl($l, $r)"
        case "ShiftLeftByUIntFixedWidth" => bits(s"dshl($l, $r)",width(t)-1,0)
      }
    case m: MemPortStatement => ports(m)
    case _ if x.getClass.getSimpleName.startsWith("Cast") =>
      val args = mutable.ArrayBuffer[Expression]()
      x.foreachExpression(args += _)
      require(args.size==1 && width(x)==width(args.head),x.getClass.getName+" "+width(x)+" vs "+args.map(width))
      value(args.head)
    case _ => sys.error(x.getClass.getName)
  }

  def declare(b: BaseType): Unit = {
    if(b.isInput) return
    val slices = parts(b)
    for ((l,h,n) <- slices) {
      val t = "U"+(h-l)
      if(b.isReg) inits.get(b) match {
        case None => emit(s"val $n = Reg($t, clk)")
        case Some(init) =>
          val v = if(slices.size==1) value(init) else lit((init.asInstanceOf[Literal].getValue >> l) & ((BigInt(1) << (h-l))-1),h-l)
          emit(s"val $n = RegInit($t, clk, asAsyncReset(reset), $v)")
      } else {
        if(!b.isOutput || slices.size>1) emit(s"val $n = Wire($t)")
        emit(s"$n := DontCare")
      }
    }
    if(slices.size>1 || (b.isReg && b.isOutput)){
      if(!b.isOutput) emit(s"val ${ref(b)} = Wire(${typ(b)})")
    }
  }

  def write(b: BaseType, v: String, lo: Int, hi: Int): Unit = {
    val data = if(parts(b).size > 1 && v.endsWith(")") && !v.head.isDigit) local(v) else v
    for((l,h,n) <- parts(b) if l>=lo && h<=hi) {
      val selected = if(l==lo && h==hi) data else bits(data,h-lo-1,l-lo)
      emit(s"$n := $selected")
    }
  }
  def body(scope: ScopeStatement): Unit = scope.foreachStatements {
    case s: DataAssignmentStatement =>
      val v = value(s.source)
      s.target match {
        case b: BaseType => write(b,v,0,b.getBitsWidth)
        case a: BitAssignmentFixed => write(a.out,v,a.bitId,a.bitId+1)
        case a: RangedAssignmentFixed => write(a.out,v,a.lo,a.hi+1)
        case a: BitAssignmentFloating =>
          for(i <- 0 until a.out.getBitsWidth)
            cond(s"eq(${value(a.bitId)}, ${lit(i,width(a.bitId))})"){write(a.out,v,i,i+1)}
      }
    case w: WhenStatement =>
      cond(value(w.cond)){body(w.whenTrue)}
      if(w.whenFalse.head != null) cond(s"not(${value(w.cond)})"){body(w.whenFalse)}
    case sw: SwitchStatement =>
      val tests = sw.elements.map { el =>
        el.keys.map {
          case k: SwitchStatementKeyBool => value(k.cond)
          case k => s"eq(${value(sw.value)}, ${value(k)})"
        }.reduce((x,y)=>s"or($x, $y)")
      }
      def cases(i: Int): Unit = {
        if(i < tests.size){
          cond(tests(i)){body(sw.elements(i).scopeStatement)}
          if(i+1 < tests.size || sw.defaultScope != null)
            cond(s"not(${tests(i)})"){cases(i+1)}
        } else body(sw.defaultScope)
      }
      cases(0)
    case _: DeclarationStatement | _: InitAssignmentStatement | _: MemPortStatement | _: AssertStatement =>
    case other => sys.error(other.getClass.getName)
  }
  def memory(m: Mem[_]): Unit = {
    require(m.initialContent == null)
    val count = banks(m)
    val w = m.getWidth/count
    def lane(i:Int) = m.getName()+(if(count>1) "_lane"+i else "")
    for(i <- 0 until count) emit(s"val ${lane(i)} = Mem(${m.wordCount}, U$w)")
    for((port,n) <- ports if port.mem==m){
      def access(i:Int, dir:String, index:Expression):String = {
        val id = n+"_lane"+i
        emit(s"val $id = memPort(${lane(i)}, $dir, ${value(index)}, clk)")
        id
      }
      def read(addr: Expression) = cat((0 until count).reverse.map(i => access(i,"read",addr)))
      port match {
        case p: MemWrite =>
          cond(value(p.writeEnable)){
            for(i <- 0 until count) {
              def store():Unit = {
                val v = bits(value(p.data),(i+1)*w-1,i*w)
                emit(s"${access(i,"write",p.address)} := $v")
              }
              if(p.mask==null) store() else cond(bits(value(p.mask),i,i)){store()}
            }
          }
        case p: MemReadSync =>
          emit(s"val $n = Reg(U${m.getWidth}, clk)")
          val data = read(p.address)
          cond(value(p.readEnable)){emit(s"$n := $data")}
        case p: MemReadAsync =>
          emit(s"val $n = Wire(U${m.getWidth})")
          emit(s"$n := ${read(p.address)}")
      }
    }
  }

  def generate():Unit = {
    emit("// VexiiRiscv and SpinalHDL library. See LICENSE.vexii and LICENSE.spinal-lib.")
    block(s"class ${c.definitionName} as ${c.definitionName}"){
      for(b <- c.getAllIo) emit(s"${if(b.isInput) "input" else "output"} ${ref(b)}: ${typ(b)}")
      for(child <- c.children) emit(s"val ${child.getName()} = Module(${child.definitionName})")
      val fields = mutable.ArrayBuffer[BaseType]()
      val mems = mutable.ArrayBuffer[Mem[_]]()
      c.dslBody.walkStatements {
        case b: BaseType => fields += b
        case m: Mem[_] => mems += m
        case p: MemPortStatement =>
          ports(p)=p.mem.getName()+"_port"+ports.size
          p match {
            case w: MemWrite if w.mask!=null => banks(w.mem)=w.mask.getWidth
            case _ =>
          }
        case s: InitAssignmentStatement => inits(s.target.asInstanceOf[BaseType])=s.source
        case s: DataAssignmentStatement => s.target match {
          case a: BitAssignmentFixed => split(a.out) ++= Seq(a.bitId,a.bitId+1)
          case a: RangedAssignmentFixed => split(a.out) ++= Seq(a.lo,a.hi+1)
          case a: BitAssignmentFloating => split(a.out) ++= (0 to a.out.getBitsWidth)
          case _:BaseType =>
        }
        case _ =>
      }
      fields.foreach(declare)
      fields.foreach { b =>
        val pieces = parts(b).map(_._3)
        if(pieces.size>1 || (b.isReg && b.isOutput))
          emit(s"${ref(b)} := ${cat(pieces.reverse)}")
      }
      mems.foreach(memory)
      if(c.definitionName == "VexiiRiscvTilelink")
        emit("cpu_logic_core.PrivilegedPlugin_logic_rdtime := 0.U(64.W)")
      body(c.dslBody)
    }
  }
}
