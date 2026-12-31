/-
  lang/AbelL1 — LGL Shimura step, piece E5 (curve case: L(O) = constants, so P ↦ (P) − (O) is injective). For
  φ = a_0 + a_1 x + b_0 y (the space L(3O), lang/AbelL2.norm_lin) a pole of order at most 1 at O means the norm has
  x-degree at most 1: its x^3-coefficient −b_0^2 and x^2-coefficient a_1^2 − b_0^2 a_2 vanish. Over a field datum
  this forces b_0 = 0 and a_1 = 0 (l1_const): φ is constant. Hence no function has a single simple pole, and
  (P) ∼ (O) only for P = O: the map E → Pic^0(E), P ↦ (P) − (O), is injective.
    l1_const
  Lean 4 core plus lang/AbelL2; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelL2

namespace AbelL1

open DetChain LibRing ChordThird ChordPoint ChordGroup AbelL2

section
variable {R : Type} (K : CRing R)

/-- **L(O) = constants: vanishing x^3- and x^2-coefficients of the norm force b_0 = 0, a_1 = 0.** -/
theorem l1_const (F : FD K) (a1 b0 a2 : R) (h3 : K.neg (K.mul b0 b0) = K.zero)
    (h2 : K.add (K.mul a1 a1) (K.neg (K.mul (K.mul b0 b0) a2)) = K.zero) : b0 = K.zero ∧ a1 = K.zero := by
  have hb : b0 = K.zero := l2_no_y K F b0 h3
  refine ⟨hb, ?_⟩
  apply sq_zero K F a1
  rw [hb] at h2
  calc K.mul a1 a1 = K.add (K.mul a1 a1) (K.neg (K.mul (K.mul K.zero K.zero) a2)) := by lib_ring
    _ = K.zero := h2

end

end AbelL1

#print axioms AbelL1.l1_const
