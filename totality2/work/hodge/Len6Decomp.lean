/-
  hodge/Len6Decomp.lean — T41 cycle 747 (goal G460): for 3 ≤ m ≤ 12 every balanced length-6 character (sorted,
  entries in (0, m)) of the Fermat fourfold of degree m splits into two nonempty balanced parts, by rfl.
  So at these degrees every Hodge character is reached by the inductive structure from curves and surfaces
  (where the Hodge conjecture holds: Lefschetz (1,1)). First indecomposable ones: m = 15 (6), m = 18 (18).

  Lean 4 core plus hodge/Len4Class (quads), hodge/Indecomp (bal, indec), rfl.
-/
import hodge.Len4Class

namespace Len6Decomp
open Indecomp Len3Class Len4Class

def ext (m : Nat) (L : List (List Nat)) : List (List Nat) :=
  (((List.range m).filter (fun x => Nat.ble 1 x)).map (fun x => (L.filter (fun l => match l with
    | y :: _ => Nat.ble x y
    | [] => false)).map (fun l => x :: l))).flatten
def quints (m : Nat) : List (List Nat) := ext m (quads m)
def sexts (m : Nat) : List (List Nat) := ext m (quints m)
def bad (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && indec m c)

set_option maxRecDepth 200000 in
theorem d3 : bad 3 = [] := rfl
set_option maxRecDepth 200000 in
theorem d4 : bad 4 = [] := rfl
set_option maxRecDepth 200000 in
theorem d5 : bad 5 = [] := rfl
set_option maxRecDepth 200000 in
theorem d6 : bad 6 = [] := rfl
set_option maxRecDepth 200000 in
theorem d7 : bad 7 = [] := rfl
set_option maxRecDepth 200000 in
theorem d8 : bad 8 = [] := rfl
set_option maxRecDepth 200000 in
theorem d9 : bad 9 = [] := rfl
set_option maxRecDepth 200000 in
theorem d10 : bad 10 = [] := rfl
set_option maxRecDepth 200000 in
theorem d11 : bad 11 = [] := rfl
set_option maxRecDepth 200000 in
theorem d12 : bad 12 = [] := rfl

end Len6Decomp

#print axioms Len6Decomp.d3
#print axioms Len6Decomp.d4
#print axioms Len6Decomp.d5
#print axioms Len6Decomp.d6
#print axioms Len6Decomp.d7
#print axioms Len6Decomp.d8
#print axioms Len6Decomp.d9
#print axioms Len6Decomp.d10
#print axioms Len6Decomp.d11
#print axioms Len6Decomp.d12
