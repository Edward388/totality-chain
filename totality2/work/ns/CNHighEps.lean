/-
  ns/CNHighEps.lean — T37 G795-P, lemma P5c-d: the high-shell step in the form of HighRec. On damped modes q = hνw ≥ 1,
  with a Young pair εη = 1 (CNDampEps.mode_eps):
      hi_mode_eps   V q²|a'|² ≤ (1 + ε)·V q²|a|² + (1 + η)h²·V|F|²
      hi_sum_eps    Σ V q²|a'|² ≤ (1 + ε)·Σ V q²|a|² + (1 + η)h²·Σ V|F|²     (V_r = 0 ∨ q_r ≥ 1)
  i.e. X_{t+1} ≤ (1 + ε)X_t + g_t with X = Σ V q²|a|², g = (1 + η)h²Σ V|F|², the hypothesis of HighRec.rec_two.

  Lean 4 core plus ns/CNDampEps, ns/TriadSum. Proofs by hand.
-/
import ns.CNDampEps
import ns.TriadSum

namespace CNHighEps
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN CNYoung TriadSum

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem hi_mode_eps (h ν w V ε η : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) (hV : P.nn V)
    (hεη : K.mul ε η = K.one) (hε : P.nn ε) (hq : Le K P K.one (K.mul h (K.mul ν w))) :
    Le K P (K.mul V (K.mul (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (dot3 K a' a')))
      (K.add (K.mul (K.add K.one ε) (K.mul V (K.mul (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (dot3 K a a))))
        (K.mul (K.mul (K.add K.one η) (K.mul h h)) (K.mul V (dot3 K F F)))) := by
  have md := CNDampEps.mode_eps K P h ν w ε η a' a F st hεη hε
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
    (le_trans' K P _ _ _ m2 ⟨K.mul (K.add K.one ε) (K.mul V (K.mul (K.add K.one (K.add d d)) D)),
      P.nn_mul _ _ (P.nn_add _ _ o hε) (P.nn_mul _ _ hV (P.nn_mul _ _ (P.nn_add _ _ o (P.nn_add _ _ hd hd)) Dn)), by lib_ring⟩)

theorem hi_sum_eps (h ν ε η : R) (w V : I → R) (a' a F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r))
    (hεη : K.mul ε η = K.one) (hε : P.nn ε)
    (hV : ∀ r, P.nn (V r)) (hq : ∀ r, V r = K.zero ∨ Le K P K.one (K.mul h (K.mul ν (w r)))) (l : List I) :
    Le K P (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r)))) l)
      (K.add (K.mul (K.add K.one ε) (lsum K (fun r => K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))) l))
        (K.mul (K.mul (K.add K.one η) (K.mul h h)) (lsum K (fun r => K.mul (V r) (dot3 K (F r) (F r))) l))) := by
  have per : ∀ r, Le K P (K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a' r) (a' r))))
      (K.add (K.mul (K.add K.one ε) (K.mul (V r) (K.mul (K.mul (K.mul h (K.mul ν (w r))) (K.mul h (K.mul ν (w r)))) (dot3 K (a r) (a r)))))
        (K.mul (K.mul (K.add K.one η) (K.mul h h)) (K.mul (V r) (dot3 K (F r) (F r))))) := by
    intro r
    cases hq r with
    | inl h0 =>
      rw [h0]
      exact ⟨K.zero, P.nn_zero, by lib_ring⟩
    | inr h1 => exact hi_mode_eps K P h ν (w r) (V r) ε η (a' r) (a r) (F r) (st r) (hV r) hεη hε h1
  refine le_trans' K P _ _ _ (lsum_le2 K P _ _ per l) ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero', NSChain.lsum_add, NSChain.lsum_mul_left, NSChain.lsum_mul_left]

end CNHighEps

#print axioms CNHighEps.hi_mode_eps
#print axioms CNHighEps.hi_sum_eps
