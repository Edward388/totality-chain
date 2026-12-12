/-
  lib/AFusionSq.lean — T46 shared library (for agent3 (SU(2): dim End(V_a ⊗ V_b))):
    w_idem       w = 0 ∨ w = 1  ⇒  w · w = w
    fusion_sq    Σ_c N_{a,a+r}^c · N_{a,a+r}^c = a + 1          (dim End(V_a ⊗ V_{a+r}) = a + 1, from multiplicity freeness)
    fusion_sq_w  Σ_c N_{a,a+r}^c · N_{a,a+r}^c · g(c) = Σ_c N_{a,a+r}^c · g(c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionPos

namespace LibAFusionSq
open LibInt LibASU2Exp LibAFusion LibAFusionCount

theorem w_idem {w : Int} (h : w = 0 ∨ w = 1) : w * w = w := by
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem fusion_sq_w (g : Nat → Int) (a r : Nat) :
    sr (fun c => wt 1 a r c * wt 1 a r c * g c) (r + 2 * a + 1) = sr (fun c => wt 1 a r c * g c) (r + 2 * a + 1) :=
  LibASU2Exp.sr_congr _ _ (fun c => by rw [w_idem (mult_free r a c)]) _

/-- **dim End(V_a ⊗ V_{a+r}) = a + 1.** -/
theorem fusion_sq (a r : Nat) :
    sr (fun c => wt 1 a r c * wt 1 a r c * 1) (r + 2 * a + 1) = ((a + 1 : Nat) : Int) := by
  rw [fusion_sq_w (fun _ => 1) a r]; exact fusion_count a r

end LibAFusionSq

#print axioms LibAFusionSq.w_idem
#print axioms LibAFusionSq.fusion_sq_w
#print axioms LibAFusionSq.fusion_sq
