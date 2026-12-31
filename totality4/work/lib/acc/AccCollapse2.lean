/-
  lib/acc/AccCollapse2.lean — T46 shared library (P vs NP cell 5' round 1726, wires_to_gates, two layers into one).
  When every upper gate i is h2 i (c i + a i * (value of the lower gate sel i)) (LibAccMergeLay: a i = 0 for a
  gate with no free predecessor, a i = its weight on the free predecessor otherwise), the two layers collapse into one
  layer over the inputs of the lower layer: gate i reads the weights of gate sel i and applies
  s |-> h2 i (c i + a i * h1 (sel i) s) (collapse2). With ACC lower gates the collapsed gates are ACC gates of the
  same modulus (collapse_acc). Depth drops by one, the number of gates stays that of the upper layer.
    collapse2, collapse_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMergeLay

namespace LibAccCollapse2
set_option autoImplicit false
open LibAccW5SplitG (layG AccG)

/-- **collapse2**: two layers become one. -/
theorem collapse2 (R K : Nat) (w1 h1 w2 h2 : Nat → Nat → Nat) (sel c a : Nat → Nat) (v : Nat → Nat) (i : Nat)
    (h : layG K w2 h2 (layG R w1 h1 v) i = h2 i (c i + a i * layG R w1 h1 v (sel i))) :
    layG K w2 h2 (layG R w1 h1 v) i =
      layG R (fun j t => w1 (sel j) t) (fun j s => h2 j (c j + a j * h1 (sel j) s)) v i := by
  rw [h]; rfl

/-- **collapse_acc**: the collapsed gates are ACC gates of modulus M. -/
theorem collapse_acc (M : Nat) (h1 h2 : Nat → Nat → Nat) (sel c a : Nat → Nat) (hh : ∀ u, AccG M (h1 u)) (j : Nat) :
    AccG M (fun s => h2 j (c j + a j * h1 (sel j) s)) :=
  LibAccMergeGate.merge_acc M (h1 (sel j)) (h2 j) (c j) (a j) (hh (sel j))

end LibAccCollapse2

#print axioms LibAccCollapse2.collapse2
#print axioms LibAccCollapse2.collapse_acc
