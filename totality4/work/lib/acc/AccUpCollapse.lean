/-
  lib/acc/AccUpCollapse.lean — T46 shared library (P vs NP cell 5' round 1727, wires_to_gates, one induction step).
  On a whole layered circuit (LibAccW5SplitG.upG over a list of layers): if every gate of the second layer is
  h2 j (c j + a j * (value of the first-layer gate sel j)) on an input v, the first two layers can be replaced by the
  single layer of LibAccCollapse2.collapse2 without changing any output (upG_collapse); the layer count drops by one,
  the wire count of the new layer is that of the second layer times the fan-in of the selected first-layer gates.
    upG_collapse, form_none
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCollapse2

namespace LibAccUpCollapse
set_option autoImplicit false
open LibAccW5SplitG (layG upG upG_congr)

/-- **upG_collapse**: the first two layers of a circuit fold into one. -/
theorem upG_collapse (R K : Nat) (w1 h1 w2 h2 : Nat → Nat → Nat) (sel c a : Nat → Nat) (L : List LibAccDepGen.Lay)
    (v : Nat → Nat)
    (h : ∀ j, layG K w2 h2 (layG R w1 h1 v) j = h2 j (c j + a j * layG R w1 h1 v (sel j))) (i : Nat) :
    upG ((R, w1, h1) :: (K, w2, h2) :: L) v i =
      upG ((R, (fun j t => w1 (sel j) t), (fun j s => h2 j (c j + a j * h1 (sel j) s))) :: L) v i :=
  upG_congr L (layG K w2 h2 (layG R w1 h1 v))
    (layG R (fun j t => w1 (sel j) t) (fun j s => h2 j (c j + a j * h1 (sel j) s)) v)
    (fun j => LibAccCollapse2.collapse2 R K w1 h1 w2 h2 sel c a v j (h j)) i

/-- **form_none**: a gate with no free predecessor has the collapse form with a = 0 (any selected gate u). -/
theorem form_none (K : Nat) (w2 h2 : Nat → Nat → Nat) (j u : Nat) (fr : Nat → Bool) (V V' : Nat → Nat)
    (hnone : ∀ t, t < K → w2 j t ≠ 0 → fr t = false) (hoff : ∀ t, t < K → fr t = false → V t = V' t) :
    layG K w2 h2 V j = h2 j (LibAccDep2Sep.gsum (fun t => w2 j t * V' t) K + 0 * V u) := by
  rw [LibAccMergeLay.merge_none K w2 h2 j fr V V' hnone hoff, Nat.zero_mul, Nat.add_zero]

end LibAccUpCollapse

#print axioms LibAccUpCollapse.upG_collapse
#print axioms LibAccUpCollapse.form_none
