/-
  ns/TimeLipW.lean — T37 cycle 1099 (goal G717, piece b3): the weighted one-step time-Lipschitz bound. Over any
  commutative ring with a nonnegative cone (h, ν, w_r, V_r ≥ 0):
    time_lipW   Σ_r V_r|a'_r − a_r|² ≤ 2h²·Σ V_r|N_r|² + 2h²ν²·Σ V_r w_r²|a_r|².
  With V = w (H¹ weight): Σ w|b₁ − a₀|² ≤ 2k²Σ w|N₀|² + 2k²ν²B, the O(k²) input of the force difference
  N₀ − N₁ in the step-size defect (DefectSum).

  Lean 4 core plus ns/TimeLip (mode_lip), ns/ForceBound (lsum_le), lib/RingTac.
-/
import ns.TimeLip

namespace TimeLipW
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstStep TimeLip

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem time_lipW (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w V : I → R) (hw : ∀ r, P.nn (w r))
    (hV : ∀ r, P.nn (V r)) (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (lsum K (fun r => K.mul (V r) (dot3 K (EnstDiff.sub3 K (a' r) (a r)) (EnstDiff.sub3 K (a' r) (a r)))) l)
      (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (N r) (N r))) l))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))
          (lsum K (fun r => K.mul (K.mul (V r) (K.mul (w r) (w r))) (dot3 K (a r) (a r))) l))) := by
  have t := lsum_le K P _ _ (fun r => le_mul_nn K P (V r) _ _ (hV r)
    (mode_lip K P h ν (w r) hh hν (hw r) (a' r) (a r) (N r) (hs r))) l
  refine le_trans' K P _ _ _ t ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  exact lsum_ext K _ _ (fun r => by lib_ring) l

end Gen

end TimeLipW

#print axioms TimeLipW.time_lipW
