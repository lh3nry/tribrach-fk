import Lean.Data.Json
import Tribrach.Schema

/-!
# Kernels: proved decisions, printed as code

A *kernel* is the pure decision at the centre of an operation (what to
answer, given what the shell read), written as a small expression whose
meaning is `eval`. A project proves its kernel equal to its Lean model
(`eval env body = encode (model inputs)` for every input), and exports it
as `tribrach.kernel.v1`: the types, the parameters, the expression and
cases (inputs with the answer the model gives). An instrument prints the
kernel as host code and replays the cases against what it printed, so the
printer is checked even though it isn't proved.

What stays outside a kernel is the shell: reading and writing the store,
locks, transactions, the network. The shell is the host's own code and is
checked separately (links, store plans, races).

The language is deliberately small: integers, strings, booleans, records,
enums, tagged unions and optionals; field access, scalar equality, `and`,
`not`, `if`, case tests and constructors. No loops, no recursion, no
arithmetic yet: decisions, not algorithms.
-/

namespace Tribrach.Kernel

open Lean

/-- A type, for printing typed host code. `named` refers to a `Decl`. -/
inductive Ty where
  | int | str | bool
  | named (name : String)
  | opt (t : Ty)
  deriving Repr, BEq, Inhabited

structure Field where
  name : String
  ty : Ty
  deriving Repr, Inhabited

/-- A record (one shape), an enum (cases without fields) or a tagged union
(cases with fields). -/
inductive Decl where
  | record (name : String) (fields : List Field)
  | enum (name : String) (cases : List String)
  | union (name : String) (cases : List (String × List Field))
  deriving Repr, Inhabited

/-- A value. A record is an `obj` with the empty tag; an enum or union case
is an `obj` tagged with the case's name. -/
inductive Val where
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | none
  | some (v : Val)
  | obj (tag : String) (fields : List (String × Val))
  deriving Repr, Inhabited

inductive Expr where
  | var (name : String)
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | get (e : Expr) (field : String)
  /-- Equality of two integers, strings or booleans. -/
  | eq (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)
  | ite (c t e : Expr)
  /-- Whether a value is the given enum or union case, or `none`/`some`. -/
  | is (e : Expr) (tag : String)
  /-- The value inside a `some`. -/
  | val (e : Expr)
  /-- A record (tag `""`) or a case of the named type. -/
  | mk (ty tag : String) (fields : List (String × Expr))
  deriving Repr, Inhabited

def Val.field (v : Val) (f : String) : Val :=
  match v with
  | .obj _ fs => (fs.lookup f).getD .none
  | _ => .none

def Val.tag : Val → String
  | .obj t _ => t
  | .none => "none"
  | .some _ => "some"
  | _ => ""

def Val.scalarEq : Val → Val → Bool
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | _, _ => false

def Val.isTrue : Val → Bool
  | .bool b => b
  | _ => false

def Val.unwrap : Val → Val
  | .some v => v
  | _ => .none

mutual
/-- What an expression means, given the parameters' values. -/
def eval (env : String → Val) : Expr → Val
  | .var x => env x
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .get e f => (eval env e).field f
  | .eq a b => .bool ((eval env a).scalarEq (eval env b))
  | .and a b => .bool ((eval env a).isTrue && (eval env b).isTrue)
  | .not a => .bool (!(eval env a).isTrue)
  | .ite c t e => if (eval env c).isTrue then eval env t else eval env e
  | .is e t => .bool ((eval env e).tag == t)
  | .val e => (eval env e).unwrap
  | .mk _ tag fs => .obj tag (evalFields env fs)

def evalFields (env : String → Val) : List (String × Expr) → List (String × Val)
  | [] => []
  | (n, e) :: rest => (n, eval env e) :: evalFields env rest
end

/-- `a.f₁ == b.f₁ && …` over the named scalar fields: how a kernel compares
two records. -/
def fieldsEq (fields : List String) (a b : Expr) : Expr :=
  match fields with
  | [] => .bool true
  | [f] => .eq (.get a f) (.get b f)
  | f :: rest => .and (.eq (.get a f) (.get b f)) (fieldsEq rest a b)

structure Param where
  name : String
  ty : Ty
  deriving Repr

/-- One input set and the answer the model gives for it. -/
structure Case where
  inputs : List (String × Val)
  output : Val

/-- One step of the shell around a kernel. `kind` is `lock`, `read`,
`decide` (calling the kernel), `write` or `unlock`; `detail` says what, in
the model's terms. -/
structure ShellStep where
  kind : String
  detail : String

/-- The order a host's shell must call its steps in, and the Lean search or
proof that shows the order is safe under concurrency. An instrument checks
the order in host code at build time. -/
structure Shell where
  checkedBy : String
  steps : List ShellStep

def shellKinds : List String := ["lock", "read", "decide", "write", "unlock"]

structure Kernel where
  /-- Its id, such as `billing.charge.decide`. -/
  id : String
  /-- The Lean definition it is proved equal to. -/
  lean : String
  /-- The theorem that proves it. -/
  theorem_ : String
  decls : List Decl
  params : List Param
  result : Ty
  body : Expr
  cases : List Case
  shell : Option Shell := none

def envOf (inputs : List (String × Val)) : String → Val :=
  fun x => (inputs.lookup x).getD .none

/-! ## JSON -/

def Ty.toJson : Ty → Json
  | .int => "int"
  | .str => "str"
  | .bool => "bool"
  | .named n => Json.mkObj [("named", n)]
  | .opt t => Json.mkObj [("opt", t.toJson)]

def Field.toJson (f : Field) : Json := Json.mkObj [("name", f.name), ("type", f.ty.toJson)]

def Decl.toJson : Decl → Json
  | .record n fs => Json.mkObj [("record", n), ("fields", Json.arr (fs.map Field.toJson).toArray)]
  | .enum n cs => Json.mkObj [("enum", n), ("cases", Json.arr (cs.map Json.str).toArray)]
  | .union n cs => Json.mkObj [("union", n), ("cases", Json.arr (cs.map fun (c, fs) =>
      Json.mkObj [("tag", c), ("fields", Json.arr (fs.map Field.toJson).toArray)]).toArray)]

partial def Val.toJson : Val → Json
  | .int n => Json.mkObj [("int", Lean.toJson n)]
  | .str s => Json.mkObj [("str", s)]
  | .bool b => Json.mkObj [("bool", b)]
  | .none => Json.mkObj [("none", Json.null)]
  | .some v => Json.mkObj [("some", v.toJson)]
  | .obj t fs => Json.mkObj [("tag", t), ("fields", Json.arr (fs.map fun (n, v) =>
      Json.arr #[n, v.toJson]).toArray)]

partial def Expr.toJson : Expr → Json
  | .var x => Json.mkObj [("var", x)]
  | .int n => Json.mkObj [("int", Lean.toJson n)]
  | .str s => Json.mkObj [("str", s)]
  | .bool b => Json.mkObj [("bool", b)]
  | .get e f => Json.mkObj [("get", e.toJson), ("field", f)]
  | .eq a b => Json.mkObj [("eq", Json.arr #[a.toJson, b.toJson])]
  | .and a b => Json.mkObj [("and", Json.arr #[a.toJson, b.toJson])]
  | .not a => Json.mkObj [("not", a.toJson)]
  | .ite c t e => Json.mkObj [("if", c.toJson), ("then", t.toJson), ("else", e.toJson)]
  | .is e t => Json.mkObj [("is", e.toJson), ("tag", t)]
  | .val e => Json.mkObj [("val", e.toJson)]
  | .mk ty t fs => Json.mkObj [("mk", ty), ("tag", t), ("fields", Json.arr (fs.map fun (n, e) =>
      Json.arr #[n, e.toJson]).toArray)]

def Shell.toJson (sh : Shell) : Json :=
  Json.mkObj [("checkedBy", sh.checkedBy), ("steps", Json.arr (sh.steps.map fun st =>
    Json.mkObj [("step", st.kind), ("detail", st.detail)]).toArray)]

def Kernel.toJson (k : Kernel) : Json :=
  Json.mkObj <| ([
    ("format", Json.str "tribrach.kernel.v1"),
    ("id", Json.str k.id),
    ("lean", Json.str k.lean),
    ("theorem", Json.str k.theorem_),
    ("decls", Json.arr (k.decls.map Decl.toJson).toArray),
    ("params", Json.arr (k.params.map fun p => Json.mkObj [("name", p.name), ("type", p.ty.toJson)]).toArray),
    ("result", k.result.toJson),
    ("body", k.body.toJson),
    ("cases", Json.arr (k.cases.map fun c => Json.mkObj [
      ("inputs", Json.arr (c.inputs.map fun (n, v) => Json.arr #[n, v.toJson]).toArray),
      ("output", c.output.toJson)]).toArray)] : List (String × Json)) ++
    (k.shell.map fun sh => [("shell", sh.toJson)]).getD []

/-- Keys in the order a reader expects them. -/
def keyOrder : List String :=
  ["format", "id", "lean", "theorem", "shell", "checkedBy", "steps", "step", "detail", "record", "enum", "union", "decls", "params", "result",
   "body", "cases", "name", "type", "named", "opt", "var", "int", "str", "bool", "none", "some",
   "get", "eq", "and", "not", "if", "then", "else", "is", "val", "mk", "tag", "field", "fields",
   "inputs", "output"]

def Kernel.render (k : Kernel) : String := Schema.renderJson k.toJson keyOrder ++ "\n"

/-! ## Types

A printer for a typed host language relies on these: every name resolves,
`eq` compares two scalars of one type, `if` branches agree, `get` reads a
record field, `is` names a real case, and `mk` gives each field, in order,
with its declared type. `val` assumes a `some`; a kernel tests `is "some"`
first, and its cases include `none`. -/

def Decl.name : Decl → String
  | .record n _ | .enum n _ | .union n _ => n

def Ty.render : Ty → String
  | .int => "int" | .str => "str" | .bool => "bool"
  | .named n => n
  | .opt t => s!"opt {t.render}"

def Ty.isScalar : Ty → Bool
  | .int | .str | .bool => true
  | _ => false

def fieldsMatch (want : List Field) (got : List (String × Ty)) : Bool :=
  want.length == got.length && (want.zip got).all fun (f, (n, t)) => f.name == n && f.ty == t

/-- Whether `mk ty tag` with fields of these types builds a value of `ty`. -/
def mkFits (decls : List Decl) (ty tag : String) (got : List (String × Ty)) : Bool :=
  match decls.find? (·.name == ty) with
  | some (.record _ want) => tag == "" && fieldsMatch want got
  | some (.enum _ cs) => cs.contains tag && got.isEmpty
  | some (.union _ cs) => match cs.find? (·.1 == tag) with
    | some (_, want) => fieldsMatch want got
    | none => false
  | none => false

/-- The expression's type, or why it has none. -/
partial def infer (decls : List Decl) (params : List Param) : Expr → Except String Ty
  | .var x => match params.find? (·.name == x) with
    | some p => pure p.ty
    | none => throw s!"unknown parameter {x}"
  | .int _ => pure .int
  | .str _ => pure .str
  | .bool _ => pure .bool
  | .get e f => do
    match ← infer decls params e with
    | .named n => match decls.find? (·.name == n) with
      | some (.record _ fs) => match fs.find? (·.name == f) with
        | some fd => pure fd.ty
        | none => throw s!"{n} has no field {f}"
      | _ => throw s!"get {f} needs a record, not {n}"
    | t => throw s!"get {f} needs a record, not {t.render}"
  | .eq a b => do
    let ta ← infer decls params a
    let tb ← infer decls params b
    if ta.isScalar && ta == tb then pure .bool
    else throw s!"eq compares two values of one scalar type, not {ta.render} and {tb.render}"
  | .and a b => do
    let ta ← infer decls params a
    let tb ← infer decls params b
    if ta == .bool && tb == .bool then pure .bool else throw "and needs two bools"
  | .not a => do
    if (← infer decls params a) == .bool then pure .bool else throw "not needs a bool"
  | .ite c t e => do
    if (← infer decls params c) != .bool then throw "if needs a bool condition"
    let tt ← infer decls params t
    let te ← infer decls params e
    if tt == te then pure tt else throw s!"if branches differ: {tt.render} and {te.render}"
  | .is e tag => do
    match ← infer decls params e with
    | .opt _ => if tag == "none" || tag == "some" then pure .bool else throw s!"an optional is none or some, not {tag}"
    | .named n => match decls.find? (·.name == n) with
      | some (.enum _ cs) => if cs.contains tag then pure .bool else throw s!"{n} has no case {tag}"
      | some (.union _ cs) => if cs.any (·.1 == tag) then pure .bool else throw s!"{n} has no case {tag}"
      | _ => throw s!"is {tag} needs an enum, union or optional, not {n}"
    | t => throw s!"is {tag} needs an enum, union or optional, not {t.render}"
  | .val e => do
    match ← infer decls params e with
    | .opt t => pure t
    | t => throw s!"val needs an optional, not {t.render}"
  | .mk ty tag fs => do
    let got ← fs.mapM fun (n, e) => do pure (n, ← infer decls params e)
    if mkFits decls ty tag got then pure (.named ty) else throw s!"mk {ty} {tag}: no such case, or its fields differ"

/-- Why the kernel can't be printed: unknown or repeated names, a body that
doesn't have the result type. Empty means it is well formed. -/
def Kernel.typeErrors (k : Kernel) : List String :=
  let names := k.decls.map Decl.name
  let rec tyOk : Ty → Bool
    | .named n => names.contains n
    | .opt t => tyOk t
    | _ => true
  let fieldTys := k.decls.flatMap fun
    | .record _ fs => fs.map (·.ty)
    | .union _ cs => cs.flatMap fun (_, fs) => fs.map (·.ty)
    | .enum _ _ => []
  let dupes := names.filter fun n => names.count n > 1
  let pdupes := (k.params.map (·.name)).filter fun n => (k.params.map (·.name)).count n > 1
  (dupes.eraseDups.map fun n => s!"{n} is declared twice") ++
  (pdupes.eraseDups.map fun n => s!"parameter {n} appears twice") ++
  ((fieldTys ++ k.params.map (·.ty) ++ [k.result]).filter (!tyOk ·) |>.map fun t =>
    s!"unknown type {t.render}") ++
  (match k.shell with
    | none => []
    | some sh =>
      (sh.steps.filter (!shellKinds.contains ·.kind) |>.map fun st => s!"unknown shell step {st.kind}") ++
      (if (sh.steps.filter (·.kind == "decide")).length == 1 then [] else ["a shell calls the kernel (decide) exactly once"])) ++
  (match infer k.decls k.params k.body with
    | .ok t => if t == k.result then [] else [s!"the body is {t.render}, not {k.result.render}"]
    | .error e => [e])

/-! ## Checks -/

partial def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .none, .none => true
  | .some a, .some b => a.beq b
  | .obj t fs, .obj u gs => t == u && fs.length == gs.length &&
      (fs.zip gs).all fun ((n, v), (m, w)) => n == m && v.beq w
  | _, _ => false

/-- The cases whose answer `eval` doesn't reproduce: empty for a kernel
proved equal to its model, which a project can `#guard`. -/
def Kernel.disagreements (k : Kernel) : List Nat :=
  (List.range k.cases.length).filter fun i =>
    match k.cases[i]? with
    | some c => !(eval (envOf c.inputs) k.body).beq c.output
    | none => false

end Tribrach.Kernel
