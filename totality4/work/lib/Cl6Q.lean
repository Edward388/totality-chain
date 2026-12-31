/-
  lib/Cl6Q.lean — T46 shared library (G1095b): the classical (6t+1) identity at a substituted variable.

  Y in R[X]/(X^{M'+1}) with Y^{2r₀+2} = 0 (r₀ ≥ 1):
    cl6_Y    (Y;Y)_r⁵ = (Y²;Y²)_{r₀}² · Σ_{|t|≤n} (6t+1) Y^{t(3t+1)/2}       (r = 2r₀+1, n = 2r₀+2)
  (Cl6Prod.cl6_prod transported by the evaluation homomorphism.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cl6Prod
import lib.EtaQuotQ

namespace LibCl6Q
open DetChain LibRing LibSum LibSemi LibInt LibTPoly LibTPChar LibQPoch LibJTPFinite LibQBinom LibTPEval LibThetaSubst LibPentSubst
  LibJacobiSubst LibZSum LibZPow LibCl6Term LibCl6Core LibCl6Prod LibEtaQuotQ

variable {R : Type} (K : CRing R)

theorem ev_S6 (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero) (hr : 1 ≤ r) (n : Nat) :
    ev K r M' Y (S6 (tpR K r) (X K r) n) = S6 (tpR K M') Y n := by
  unfold S6 zs
  rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by
    rw [ev_mul K r M' Y hY, ev_castZ, ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

/-- **(Y;Y)⁵ = (Y²;Y²)²·Σ(6t+1)Y^{t(3t+1)/2}** at any Y with Y^{2r₀+2} = 0. -/
theorem cl6_Y (r0 : Nat) (h1 : 1 ≤ r0) (M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r0 + r0 + 1 + 1) = (tpR K M').zero) :
    (tpR K M').mul (qp (tpR K M') Y (r0 + r0 + 1))
      ((tpR K M').mul (qp (tpR K M') Y (r0 + r0 + 1))
        ((tpR K M').mul (qp (tpR K M') Y (r0 + r0 + 1))
          ((tpR K M').mul (qp (tpR K M') Y (r0 + r0 + 1)) (qp (tpR K M') Y (r0 + r0 + 1)))))
    = (tpR K M').mul
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) r0) (qp (tpR K M') (pw (tpR K M') Y 2) r0))
        (S6 (tpR K M') Y (r0 + r0 + 2)) := by
  have hr : 1 ≤ r0 + r0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h := congrArg (ev K (r0 + r0 + 1) M' Y) (cl6_prod K r0 h1)
  rw [ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_qpg K _ M' Y hY,
    ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_qpg K _ M' Y hY, ev_S6 K _ M' Y hY hr, ev_pw K _ M' Y hY, ev_X K _ M' Y hY hr] at h
  exact h

end LibCl6Q

#print axioms LibCl6Q.cl6_Y

#print axioms LibCl6Q.ev_S6
