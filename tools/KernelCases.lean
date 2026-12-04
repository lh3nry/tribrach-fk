import Tribrach.Kernel
import Tribrach.Schema

/-!
Writes and checks `tests/conformance/kernels.json`: neutral
`tribrach.kernel.v1` kernels whose cases `Tribrach.Kernel.eval` computes,
and malformed kernels with the reason `Kernel.typeErrors` gives. An
instrument prints each kernel as host code and replays its cases; it
refuses to print each malformed one.

* `lake env lean --run tools/KernelCases.lean` checks the committed file;
* `lake env lean --run tools/KernelCases.lean write` rewrites it.

Between them the kernels use every `Expr` form, every `Ty`, records, enums
and unions as parameters and results, optionals present and absent, and
`eq` on integers, strings and booleans.
-/

open Lean Tribrach Kernel

/-! ## A library loan -/

def loanDecls : List Decl := [
  .enum "Status" ["active", "suspended"],
  .record "Member" [⟨"name", .str⟩, ⟨"status", .named "Status"⟩, ⟨"limit", .int⟩],
  .record "Loan" [⟨"title", .str⟩, ⟨"copies", .int⟩, ⟨"rush", .bool⟩],
  .record "Hold" [⟨"memberName", .str⟩, ⟨"title", .str⟩],
  .enum "Speed" ["normal", "rush"],
  .record "Receipt" [⟨"title", .str⟩, ⟨"copies", .int⟩],
  .union "Answer" [("lent", [⟨"receipt", .named "Receipt"⟩, ⟨"speed", .named "Speed"⟩]),
    ("held", [⟨"by", .str⟩]), ("refused", [⟨"reason", .str⟩])]]

def loanParams : List Param :=
  [⟨"member", .named "Member"⟩, ⟨"loan", .named "Loan"⟩, ⟨"hold", .opt (.named "Hold")⟩]

def refuse (r : String) : Kernel.Expr := .mk "Answer" "refused" [("reason", .str r)]

def loanBody : Kernel.Expr :=
  .ite (.is (.get (.var "member") "status") "suspended") (refuse "member suspended")
  (.ite (.eq (.get (.var "loan") "copies") (.int 0)) (refuse "no copies asked for")
  (.ite (.and (.is (.var "hold") "some")
      (.and (.eq (.get (.val (.var "hold")) "title") (.get (.var "loan") "title"))
        (.not (.eq (.get (.val (.var "hold")) "memberName") (.get (.var "member") "name")))))
    (.mk "Answer" "held" [("by", .get (.val (.var "hold")) "memberName")])
  (.ite (.and (.eq (.get (.var "loan") "rush") (.bool true))
      (.eq (.get (.var "loan") "copies") (.get (.var "member") "limit")))
    (refuse "rush loans stay under the limit")
    (.mk "Answer" "lent" [
      ("receipt", .mk "Receipt" "" [("title", .get (.var "loan") "title"),
        ("copies", .get (.var "loan") "copies")]),
      ("speed", .ite (.get (.var "loan") "rush") (.mk "Speed" "rush" []) (.mk "Speed" "normal" []))]))))

def member (status : String) : Val :=
  .obj "" [("name", .str "ana"), ("status", .obj status []), ("limit", .int 3)]

def loan (title : String) (copies : Int) (rush : Bool) : Val :=
  .obj "" [("title", .str title), ("copies", .int copies), ("rush", .bool rush)]

def hold (who title : String) : Val := .some (.obj "" [("memberName", .str who), ("title", .str title)])

def loanInputs : List (List (String × Val)) :=
  ["active", "suspended"].flatMap fun s =>
    [loan "atlas" 1 false, loan "atlas" 3 true, loan "atlas" 0 false, loan "atlas" 2 true,
     loan "Atlas" 1 false].flatMap fun l =>
      [Val.none, hold "ana" "atlas", hold "ben" "atlas", hold "ben" "maps"].map fun h =>
        [("member", member s), ("loan", l), ("hold", h)]

def withCases (k : Kernel) (inputs : List (List (String × Val))) : Kernel :=
  { k with cases := inputs.map fun i => { inputs := i, output := eval (envOf i) k.body } }

def loanShell : Shell := { checkedBy := "none (a conformance case)", steps := [
  ⟨"lock", "the title"⟩, ⟨"read", "a hold on the title (hold)"⟩, ⟨"decide", "the kernel"⟩,
  ⟨"write", "the loan, when lent"⟩, ⟨"unlock", "the title"⟩] }

def loanKernel : Kernel := withCases
  { id := "conformance.loan.decide", lean := "Tribrach.Kernel.eval", theorem_ := "rfl",
    decls := loanDecls, params := loanParams, result := .named "Answer", body := loanBody, cases := [],
    shell := some loanShell }
  loanInputs

/-! ## Scalars in, scalar out -/

def flagKernel : Kernel := withCases
  { id := "conformance.flag.decide", lean := "Tribrach.Kernel.eval", theorem_ := "rfl",
    decls := [], params := [⟨"n", .int⟩, ⟨"s", .str⟩, ⟨"b", .bool⟩], result := .bool,
    body := .ite (.eq (.var "n") (.int (-1))) (.eq (.var "s") (.str "é \"q\""))
      (.and (.not (.var "b")) (.eq (.var "b") (.bool false))), cases := [] }
  ([-1, 0, 7].flatMap fun n => ["", "é \"q\"", "E"].flatMap fun s => [true, false].map fun b =>
    [("n", .int n), ("s", .str s), ("b", .bool b)])

/-! ## Malformed kernels -/

def twice : Shell := { checkedBy := "rfl", steps := [⟨"lock", "the title"⟩, ⟨"decide", "the kernel"⟩, ⟨"decide", "the kernel again"⟩, ⟨"unlock", "the title"⟩] }

def malformed : List (String × Kernel) := [
  ("unknown-parameter", { loanKernel with body := .get (.var "patron") "name" }),
  ("eq-across-types", { loanKernel with
    body := .ite (.eq (.get (.var "loan") "copies") (.get (.var "loan") "title")) (refuse "x") (refuse "y") }),
  ("branches-differ", { loanKernel with body := .ite (.bool true) (refuse "x") (.str "y") }),
  ("no-such-field", { loanKernel with body := .mk "Answer" "held" [("by", .get (.var "loan") "author")] }),
  ("no-such-case", { loanKernel with body := .ite (.is (.var "hold") "maybe") (refuse "x") (refuse "y") }),
  ("mk-missing-field", { loanKernel with body := .mk "Answer" "held" [] }),
  ("get-on-optional", { loanKernel with body := .mk "Answer" "held" [("by", .get (.var "hold") "memberName")] }),
  ("wrong-result", { loanKernel with body := .bool true }),
  ("unknown-type", { loanKernel with params := loanParams ++ [⟨"x", .named "Shelf"⟩] }),
  ("declared-twice", { loanKernel with decls := loanDecls ++ [.enum "Speed" ["slow"]] }),
  ("shell-decides-twice", { loanKernel with shell := some twice })]

def kernels : List Kernel := [loanKernel, flagKernel]

def order : List String :=
  ["description", "kernels", "malformed", "id", "kernel", "errors"] ++ Kernel.keyOrder

def file : Json := Json.mkObj [
  ("description", "Kernels with cases computed by Tribrach.Kernel.eval: print each as host code and replay its cases. Malformed kernels with the errors Kernel.typeErrors gives: refuse to print each (the wording is core's; an instrument uses its own diagnostics). Written by tools/KernelCases.lean."),
  ("kernels", Json.arr (kernels.map Kernel.toJson).toArray),
  ("malformed", Json.arr (malformed.map fun (id, k) => Json.mkObj [
    ("id", id), ("errors", Json.arr (k.typeErrors.map Json.str).toArray), ("kernel", k.toJson)]).toArray)]

def path : System.FilePath := "tests/conformance/kernels.json"

def main (args : List String) : IO UInt32 := do
  let mut bad := false
  for k in kernels do
    for e in k.typeErrors do
      IO.eprintln s!"problem: {k.id}: {e}"; bad := true
  for (id, k) in malformed do
    if k.typeErrors.isEmpty then
      IO.eprintln s!"problem: malformed {id} type-checks"; bad := true
  if bad then return 1
  let text := Schema.renderJson file order ++ "\n"
  let n := (kernels.map (·.cases.length)).foldl (· + ·) 0
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {kernels.length} kernels, {n} cases, {malformed.length} malformed"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: {n} cases match Tribrach.Kernel"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/KernelCases.lean write`"
  return 1
