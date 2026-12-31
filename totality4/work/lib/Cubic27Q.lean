/-
  lib/Cubic27Q.lean — T46 shared library (G1101c): the cubic theta identity at a substituted variable.

  Y in R[X]/(X^{M'+1}) with Y^{r+1} = 0 (r ≥ 1), N = 2r+1:
    cubic_Y   (Y³;Y³)_{3N}² = φ_N(Y⁹)·ψ(Y²) − Y²·φ_{3N}(Y)·ψ_N(Y¹⁸)      (sums as in Phi27b.cubic27)
  (Phi27b.cubic27 transported by the evaluation homomorphism.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Phi27b
import lib.EtaQuotQ

namespace LibCubic27Q
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibQuintTerm LibQBinom LibTPoly LibTPChar LibQPoch LibTPEval LibThetaSubst
  LibEtaQuotQ LibPhi27 LibPhi27b

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

include hY in
theorem ev_zs_pw (hr : 1 ≤ r) (e : Int → Nat) (W : Nat) (c : Nat) :
    ev K r M' Y (zs (tpR K r) (fun k => pw (tpR K r) (pw (tpR K r) (X K r) c) (e k)) W) = zs (tpR K M') (fun k => pw (tpR K M') (pw (tpR K M') Y c) (e k)) W := by
  unfold zs; rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by rw [ev_pw K r M' Y hY, ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

include hY in
theorem ev_zs_pw1 (hr : 1 ≤ r) (e : Int → Nat) (W : Nat) :
    ev K r M' Y (zs (tpR K r) (fun k => pw (tpR K r) (X K r) (e k)) W) = zs (tpR K M') (fun k => pw (tpR K M') Y (e k)) W := by
  unfold zs; rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by rw [ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

include hY in
theorem ev_sum_pw (hr : 1 ≤ r) (e : Nat → Nat) (W c : Nat) :
    ev K r M' Y (sum (toSemi (tpR K r)) (fun i => pw (tpR K r) (pw (tpR K r) (X K r) c) (e i)) (rng W))
      = sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (pw (tpR K M') Y c) (e i)) (rng W) := by
  rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by rw [ev_pw K r M' Y hY, ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

include hY in
theorem ev_S18 (hr : 1 ≤ r) (W : Nat) : ev K r M' Y (S18 (tpR K r) (X K r) W) = S18 (tpR K M') Y W := by
  unfold S18; rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by rw [ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

include hY in
theorem cubic_Y (hr : 1 ≤ r) :
    (tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 3) ((r + r + 1) + (r + r + 1) + (r + r + 1)))
      (qp (tpR K M') (pw (tpR K M') Y 3) ((r + r + 1) + (r + r + 1) + (r + r + 1)))
    = (tpR K M').add
        ((tpR K M').mul (zs (tpR K M') (fun d => pw (tpR K M') (pw (tpR K M') Y 3) (3 * sqN d)) (r + r + 1))
          (sum (toSemi (tpR K M')) (fun i => pw (tpR K M') (pw (tpR K M') Y 2) (tri (i + 1))) (rng (3 * ((r + r + 1) + (r + r + 1) + 1)))))
        ((tpR K M').neg ((tpR K M').mul (pw (tpR K M') Y 2)
          ((tpR K M').mul (zs (tpR K M') (fun k => pw (tpR K M') Y (sqN k)) (3 * (r + r + 1))) (S18 (tpR K M') Y (r + r + 1))))) := by
  have h := congrArg (ev K r M' Y) (cubic27 K r hr)
  rw [ev_mul K r M' Y hY, ev_qpg K r M' Y hY, ev_pw K r M' Y hY, ev_X K r M' Y hY hr, ev_add, ev_mul K r M' Y hY,
    ev_zs_pw K r M' Y hY hr, ev_sum_pw K r M' Y hY hr, ev_neg, ev_mul K r M' Y hY, ev_pw K r M' Y hY, ev_X K r M' Y hY hr,
    ev_mul K r M' Y hY, ev_zs_pw1 K r M' Y hY hr, ev_S18 K r M' Y hY hr] at h
  exact h

end LibCubic27Q

#print axioms LibCubic27Q.cubic_Y

#print axioms LibCubic27Q.ev_zs_pw
#print axioms LibCubic27Q.ev_zs_pw1
#print axioms LibCubic27Q.ev_sum_pw
#print axioms LibCubic27Q.ev_S18
