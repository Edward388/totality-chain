/-
  lib/PentSubst.lean — T46 shared library (G1083): Euler's pentagonal theorem at a substituted variable.

  For Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (e.g. Y = X² for (q²;q²)), N = 2r + 1:
    pent_subst   (Y; Y)_{3N} = Σ_{k≤N} (−1)ᵏ Y^{k(3k+1)/2} + Σ_{k≤N} (−1)^{k+1} Y^{(k+1)(3k+2)/2}
  (PentTrunc transported by the evaluation homomorphism of TPEval / ThetaSubst.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentTrunc
import lib.ThetaSubst

namespace LibPentSubst
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPEval LibThetaSubst LibPentTrunc

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

include hY in
theorem ev_qp (hr : 1 ≤ r) (m : Nat) : ev K r M' Y (qp (tpR K r) (X K r) m) = qp (tpR K M') Y m := by
  unfold qp
  rw [ev_prodF K r M' Y hY]
  exact prodF_ext (tpR K M') _ _ (fun i => by
    show ev K r M' Y ((tpR K r).add (tpR K r).one ((tpR K r).neg (pw (tpR K r) (X K r) (i + 1))))
      = (tpR K M').add (tpR K M').one ((tpR K M').neg (pw (tpR K M') Y (i + 1)))
    rw [ev_add, ev_one, ev_neg, ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) m

include hY in
theorem ev_sgn (hr : 1 ≤ r) (k e : Nat) :
    ev K r M' Y ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k) (pw (tpR K r) (X K r) e))
      = (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k) (pw (tpR K M') Y e) := by
  rw [ev_mul K r M' Y hY, ev_pw K r M' Y hY, ev_pw K r M' Y hY, ev_neg, ev_one, ev_X K r M' Y hY hr]

include hY in
/-- **Pentagonal theorem at Y** (Y^{r+1} = 0, r ≥ 1). -/
theorem pent_subst (hr : 1 ≤ r) :
    qp (tpR K M') Y ((r + r + 1) + (r + r + 1) + (r + r + 1))
      = (tpR K M').add
          (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) k)
            (pw (tpR K M') Y (tri k + tri k + tri k + (k + k)))) (rng (r + r + 1 + 1)))
          (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') ((tpR K M').neg (tpR K M').one) (k + 1))
            (pw (tpR K M') Y (tri (k + 1) + tri (k + 1) + tri (k + 1) + (k + 1)))) (rng (r + r + 1 + 1))) := by
  have h := congrArg (ev K r M' Y) (pent_trunc K r)
  rw [ev_qp K r M' Y hY hr, ev_add, ev_sum, ev_sum] at h
  rw [h, sum_ext (toSemi (tpR K M')) _ _ (fun k => ev_sgn K r M' Y hY hr k _),
    sum_ext (toSemi (tpR K M')) _ _ (fun k => ev_sgn K r M' Y hY hr (k + 1) _)]

end LibPentSubst

#print axioms LibPentSubst.pent_subst

#print axioms LibPentSubst.ev_qp
#print axioms LibPentSubst.ev_sgn
