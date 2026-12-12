/-
  lib/Theta2Subst.lean — T46 shared library (G940b): substitution version of the θ₂ product formula.

    theta2_subst   if Y^{R′+1} = 0 (e.g. Y = Q⁴, 4(R′+1) > M″) then in R[Q]/(Q^{M″+1})
                   (Y²;Y²)_{2N}·Π_{n<N}(1+Y^{2n+2})(1+Y^{2n}) = Σ_{k≤K₀} Y^{k²+k} + Σ_{k<K₀} Y^{2tri(k+1)}
  Multiplying Y = Q⁴ by Q gives the Σ_{d odd} Q^{d²} = 2Σ_k Q^{(2k+1)²} side (agent3 G44d odd A_p). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2Ring
import lib.ThetaSubst

namespace LibTheta2Subst
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPEval LibThetaSubst LibTheta2Ring

variable {R : Type} (K : CRing R)

theorem theta2_subst (r0 K0 R' M'' : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (hR : R' + K0 ≤ r0 + r0 + 1)
    (Y : TP R M'') (hY : pw (tpR K M'') Y (R' + 1) = (tpR K M'').zero) (hR1 : 1 ≤ R') :
    (tpR K M'').mul (qp (tpR K M'') ((tpR K M'').mul Y Y) ((K0 + r0) + (K0 + r0)))
        ((tpR K M'').mul (prodF (tpR K M'') (fun n => (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n + 2))) (K0 + r0))
          (prodF (tpR K M'') (fun n => (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n))) (K0 + r0)))
      = (tpR K M'').add (sum (toSemi (tpR K M'')) (fun k => pw (tpR K M'') Y (k * k + k)) (rng (K0 + 1)))
          (sum (toSemi (tpR K M'')) (fun k => pw (tpR K M'') Y (tri (k + 1) + tri (k + 1))) (rng K0)) := by
  have h := congrArg (ev K R' M'' Y) (theta2_ring K r0 K0 R' hK2 hR)
  have hX := ev_X K R' M'' Y hY hR1
  unfold qp at h ⊢
  rw [ev_mul K _ M'' Y hY, ev_mul K _ M'' Y hY, ev_prodF K _ M'' Y hY, ev_prodF K _ M'' Y hY, ev_prodF K _ M'' Y hY,
    ev_add, ev_sum, ev_sum] at h
  have f0 : ∀ i, ev K R' M'' Y (sub (tpR K R') (tpR K R').one (pw (tpR K R') ((tpR K R').mul (X K R') (X K R')) (i + 1)))
      = sub (tpR K M'') (tpR K M'').one (pw (tpR K M'') ((tpR K M'').mul Y Y) (i + 1)) := by
    intro i
    show ev K _ M'' Y ((tpR K _).add _ ((tpR K _).neg _)) = (tpR K M'').add _ ((tpR K M'').neg _)
    rw [ev_add, ev_one, ev_neg, ev_pw K _ M'' Y hY, ev_mul K _ M'' Y hY, hX]
  have f1 : ∀ n, ev K R' M'' Y ((tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n + 2)))
      = (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n + 2)) := by
    intro n; rw [ev_add, ev_one, ev_pw K _ M'' Y hY, hX]
  have f2 : ∀ n, ev K R' M'' Y ((tpR K R').add (tpR K R').one (pw (tpR K R') (X K R') (n + n)))
      = (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n)) := by
    intro n; rw [ev_add, ev_one, ev_pw K _ M'' Y hY, hX]
  have g1 : ∀ k, ev K R' M'' Y (pw (tpR K R') (X K R') (k * k + k)) = pw (tpR K M'') Y (k * k + k) := by
    intro k; rw [ev_pw K _ M'' Y hY, hX]
  have g2 : ∀ k, ev K R' M'' Y (pw (tpR K R') (X K R') (tri (k + 1) + tri (k + 1))) = pw (tpR K M'') Y (tri (k + 1) + tri (k + 1)) := by
    intro k; rw [ev_pw K _ M'' Y hY, hX]
  rw [prodF_ext (tpR K M'') _ _ f0, prodF_ext (tpR K M'') _ _ f1, prodF_ext (tpR K M'') _ _ f2,
    sum_ext (toSemi (tpR K M'')) _ _ g1, sum_ext (toSemi (tpR K M'')) _ _ g2] at h
  exact h

end LibTheta2Subst

#print axioms LibTheta2Subst.theta2_subst
