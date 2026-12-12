/-
  ns/CNHighShell.lean — T37 G795-P, lemma P5b (mode and sum form): on the CN-damped modes q = hνw ≥ 1 the new
  amplitude is controlled by the old one and a negative Sobolev norm of the force, with no loss in q:
      V q²|a'|² ≤ 2 V q²|a|² + 2h² V|F|²                         (hi_mode, q ≥ 1, V ≥ 0)
  (from CNHighDamp.mode_damp: (1 + q)² ≥ q² and (1 − q)² ≤ q² for q ≥ 1). With V_r = ν_r = 1/w_r this reads
  h²ν² w|a'|² ≤ 2h²ν² w|a|² + 2h² ν_r|F|², i.e. Z_high(a') ≤ 2 Z_high(a) + (2/ν²)‖F‖²_{H⁻¹} (ForceHm1 bounds the last
  term). The sum form allows V_r = 0 on the modes that are not damped:
      Σ V q²|a'|² ≤ 2 Σ V q²|a|² + 2h² Σ V|F|²                  (hi_sum, V_r = 0 ∨ q_r ≥ 1)

  Lean 4 core plus ns/CNHighDamp. Proofs by hand.
-/
import ns.CNHighDamp
import ns.TriadSum

namespace CNHighShell
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem hi_mode (h ν w V : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) (hV : P.nn V)
    (hq : Le K P K.one (K.mul h (K.mul ν w))) :
    Le K P (K.mul V (K.mul (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (dot3 K a' a')))
      (K.add (K.mul (K.add K.one K.one) (K.mul V (K.mul (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (dot3 K a a))))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul V (dot3 K F F)))) := by
  have md := CNHighDamp.mode_damp K P h ν w a' a F st
  have m2 := le_mul_nn' K P V _ _ hV md
  have D'n := d3nn K P a'
  have Dn := d3nn K P a
  generalize dot3 K a' a' = D' at m2 D'n ⊢
  generalize dot3 K a a = D at m2 Dn ⊢
  generalize dot3 K F F = FF at m2 ⊢
  generalize K.mul h (K.mul ν w) = q at m2 hq ⊢
  obtain ⟨d, hd, e⟩ := hq
  subst e
  have o := one_nn K P
  refine le_trans' K P _ _ _ ⟨K.mul V (K.mul (K.add K.one (K.add (K.add K.one d) (K.add K.one d))) D'),
      P.nn_mul _ _ hV (P.nn_mul _ _ (P.nn_add _ _ o (P.nn_add _ _ (P.nn_add _ _ o hd) (P.nn_add _ _ o hd))) D'n), by lib_ring⟩
    (le_trans' K P _ _ _ m2 ⟨K.mul (K.add K.one K.one) (K.mul V (K.mul (K.add K.one (K.add d d)) D)),
      P.nn_mul _ _ (P.nn_add _ _ o o) (P.nn_mul _ _ hV (P.nn_mul _ _ (P.nn_add _ _ o (P.nn_add _ _ hd hd)) Dn)), by lib_ring⟩)

/-- **High-shell sum**: Σ V q²|a'|² ≤ 2 Σ V q²|a|² + 2h² Σ V|F|² when each V_r = 0 or q_r ≥ 1. -/
theorem hi_sum (h ν : R) (w V : I → R) (a' a F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r))
    (hV : ∀ r, P.nn (V r)) (hq : ∀ r, V r = K.zero ∨ Le K P K.one (K.mul h (K.mul ν (w r)))) (l : List I) :
    Le K P (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r)))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F r) (F r))) l))) := by
  have per : ∀ r, Le K P (K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r))))
      (K.add (K.mul (K.add K.one K.one) (K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))))
        (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul (V r) (dot3 K (F r) (F r))))) := by
    intro r
    cases hq r with
    | inl h0 =>
      rw [h0]
      exact ⟨K.zero, P.nn_zero, by lib_ring⟩
    | inr h1 => exact hi_mode K P h ν (w r) (V r) (a' r) (a r) (F r) (st r) (hV r) h1
  refine le_trans' K P _ _ _ (lsum_le2 K P _ _ per l) ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero', NSChain.lsum_add, NSChain.lsum_mul_left, NSChain.lsum_mul_left]

end CNHighShell

#print axioms CNHighShell.hi_mode
#print axioms CNHighShell.hi_sum
