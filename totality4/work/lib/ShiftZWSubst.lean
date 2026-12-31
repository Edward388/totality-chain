/-
  lib/ShiftZWSubst.lean — T46 shared library (G1087c): the shifted triple product at a unit constant, at a substituted variable.

  For Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (r ≥ 1; e.g. Y = X⁴), c c' = 1 in R, N = 2r + 2:
    shift_subst   (Y;Y)_{2N}·Π_{i<N}(1 + Y^{i+1}c)(1 + Yⁱc') = Σ_{k≤N} cᵏ Y^{k(k+1)/2} + Σ_{k≤N} c'^{k+1} Y^{k(k+1)/2}
  (ShiftZW.shift_zw transported by the evaluation homomorphism of TPEval / ThetaSubst; constants are ι(c).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShiftZW
import lib.PentSubst

namespace LibShiftZWSubst
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPEval LibThetaSubst LibPentSubst LibShiftZW LibQVander

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

include hY in
theorem ev_P (x : TP R r) : ∀ m t, ev K r M' Y (P (tpR K r) x m t) = P (tpR K M') (ev K r M' Y x) m (ev K r M' Y t)
  | 0, _ => ev_one K r M' Y
  | m + 1, t => by
    show ev K r M' Y ((tpR K r).mul ((tpR K r).add (tpR K r).one t) (P (tpR K r) x m ((tpR K r).mul x t)))
      = (tpR K M').mul ((tpR K M').add (tpR K M').one (ev K r M' Y t)) (P (tpR K M') (ev K r M' Y x) m ((tpR K M').mul (ev K r M' Y x) (ev K r M' Y t)))
    rw [ev_mul K r M' Y hY, ev_add, ev_one, ev_P x m, ev_mul K r M' Y hY]

include hY in
theorem ev_term (hr : 1 ≤ r) (c : R) (k e : Nat) :
    ev K r M' Y ((tpR K r).mul (pw (tpR K r) (iota K r c) k) (pw (tpR K r) (X K r) e))
      = (tpR K M').mul (pw (tpR K M') (iota K M' c) k) (pw (tpR K M') Y e) := by
  rw [ev_mul K r M' Y hY, ev_pw K r M' Y hY, ev_pw K r M' Y hY, ev_iota, ev_X K r M' Y hY hr]

include hY in
/-- **Shifted triple product at a unit constant, at Y.** -/
theorem shift_subst (hr : 1 ≤ r) (c c' : R) (h : K.mul c c' = K.one) :
    (tpR K M').mul (qp (tpR K M') Y ((r + r + 2) + (r + r + 2)))
      ((tpR K M').mul (P (tpR K M') Y (r + r + 2) ((tpR K M').mul Y (iota K M' c))) (P (tpR K M') Y (r + r + 2) (iota K M' c')))
    = (tpR K M').add
        (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (iota K M' c) k) (pw (tpR K M') Y (tri (k + 1)))) (rng (r + r + 2 + 1)))
        (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (iota K M' c') (k + 1)) (pw (tpR K M') Y (tri (k + 1)))) (rng (r + r + 2 + 1))) := by
  have hzw : (tpR K r).mul (iota K r c) (iota K r c') = (tpR K r).one := by rw [← iota_mul, h, iota_one]
  have h0 := congrArg (ev K r M' Y) (shift_zw K r (iota K r c) (iota K r c') hzw)
  rw [ev_mul K r M' Y hY, ev_qp K r M' Y hY hr, ev_mul K r M' Y hY, ev_P K r M' Y hY, ev_P K r M' Y hY, ev_X K r M' Y hY hr,
    ev_mul K r M' Y hY, ev_X K r M' Y hY hr, ev_iota, ev_iota, ev_add, ev_sum, ev_sum] at h0
  rw [h0, sum_ext (toSemi (tpR K M')) _ _ (fun k => ev_term K r M' Y hY hr c k _),
    sum_ext (toSemi (tpR K M')) _ _ (fun k => ev_term K r M' Y hY hr c' (k + 1) _)]

end LibShiftZWSubst

#print axioms LibShiftZWSubst.shift_subst

#print axioms LibShiftZWSubst.ev_P
#print axioms LibShiftZWSubst.ev_term
