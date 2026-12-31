/-
  a3_oleancmp — compare the declarations stored in two .olean files of one module.
  usage: lean --run a3_oleancmp.lean OLD.olean NEW.olean
  Prints the numbers of declarations and every name whose kind, type or value differs or which is in one file only.
  CMP_SAME means that the two files declare the same constants with the same types and values, so a module built on one is valid on the other.
-/
import Lean
open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def main (a : List String) : IO UInt32 := do
  let [o, n] := a | do IO.println "two files"; return 2
  let (d1, _) ← readModuleData o
  let (d2, _) ← readModuleData n
  let mut m : Std.HashMap Name ConstantInfo := {}
  for c in d1.constants do m := m.insert c.name c
  let mut bad := 0
  for c in d2.constants do
    match m[c.name]? with
    | none => bad := bad + 1; IO.println s!"ONLY_NEW {c.name}"
    | some b =>
      if kind b != kind c || b.levelParams != c.levelParams || b.type != c.type then bad := bad + 1; IO.println s!"STATEMENT {c.name}"
      else if (b.value? (allowOpaque := true)) != (c.value? (allowOpaque := true)) then bad := bad + 1; IO.println s!"VALUE {c.name}"
      m := m.erase c.name
  for (k, _) in m.toList do bad := bad + 1; IO.println s!"ONLY_OLD {k}"
  IO.println s!"imports equal {d1.imports.map (·.module) == d2.imports.map (·.module)}, declarations {d1.constants.size} {d2.constants.size}, different {bad}"
  IO.println (if bad == 0 then "CMP_SAME" else "CMP_DIFFERENT")
  return (if bad == 0 then 0 else 1)
