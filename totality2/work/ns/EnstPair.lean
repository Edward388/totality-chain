/-
  ns/EnstPair.lean — T37 cycle 973 (goal G638, piece a): the pairing inequality for the enstrophy step, over any
  commutative ring with a nonnegative cone. For weights w_r (w_r = |k_r|² in the enstrophy step), vectors a_r, N_r:
    pair_bound   2ε Σ_r w_r (a_r·N_r) ≤ ε² Σ_r w_r²|a_r|² + Σ_r |N_r|²
  from Σ_r |ε w_r a_r − N_r|² ≥ 0. With ForceUniform (Σ|N_r|² ≤ 135 ι² H Z, H ≤ Σ w_r²|a_r|²) the nonlinear term
  of d/dt Σ|k|²|a|² is at most (ε² + 135 ι² Z)/(2ε) · Σ|k|⁴|a|², which the dissipation 2ν Σ|k|⁴|a|² absorbs when
  Z = Σ|k|²|a|² is small — the N-uniform small-data enstrophy bound.

  Lean 4 core plus ns/ForceBound (lsum_le), ns/FourierGalerkin (V3, dot3), lib/RingTac.
-/
import ns.ForceBound

namespace EnstPair
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem pair_one (ε w : R) (a N : V3 R) :
    Le K P (K.mul (K.mul (K.add K.one K.one) ε) (K.mul w (dot3 K a N)))
      (K.add (K.mul (K.mul ε ε) (K.mul (K.mul w w) (dot3 K a a))) (dot3 K N N)) := by
  refine ⟨K.add (K.add (K.mul (K.add (K.mul (K.mul ε w) a.x) (K.neg N.x)) (K.add (K.mul (K.mul ε w) a.x) (K.neg N.x)))
      (K.mul (K.add (K.mul (K.mul ε w) a.y) (K.neg N.y)) (K.add (K.mul (K.mul ε w) a.y) (K.neg N.y))))
      (K.mul (K.add (K.mul (K.mul ε w) a.z) (K.neg N.z)) (K.add (K.mul (K.mul ε w) a.z) (K.neg N.z))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _), ?_⟩
  unfold dot3
  lib_ring

theorem pair_bound (l : List I) (ε : R) (w : I → R) (a N : I → V3 R) :
    Le K P (lsum K (fun r => K.mul (K.mul (K.add K.one K.one) ε) (K.mul (w r) (dot3 K (a r) (N r)))) l)
      (K.add (K.mul (K.mul ε ε) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a r) (a r))) l))
        (lsum K (fun r => dot3 K (N r) (N r)) l)) := by
  have h := lsum_le K P _ _ (fun r => pair_one K P ε (w r) (a r) (N r)) l
  rw [lsum_add, lsum_mul_left K (K.mul ε ε)] at h
  exact h

end Gen

end EnstPair

#print axioms EnstPair.pair_one
#print axioms EnstPair.pair_bound
