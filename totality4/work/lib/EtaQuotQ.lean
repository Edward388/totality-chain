/-
  lib/EtaQuotQ.lean — T46 shared library (G1090): the 27a weight-3/2 factor in agent1's variable.

  Transport of EtaQuot.eta27_quot along X ↦ Y (Y^{2r₀+2} = 0), then Y = q³ and one more factor q:
    eta27_Y    (Y;Y)²·(Y⁴;Y⁴)² = (Y²;Y²)·Σ_t (3t+1) Y^{t(3t+2)}
    eta27_q    in R[q]/(q^{M'+1}) with M' < 6r₀ + 6:  q·(q³;q³)²(q¹²;q¹²)² = (q⁶;q⁶)·Σ_{t} (3t+1) q^{(3t+1)²}
               i.e. A1 = Σ_{u≡1 (3)} u q^{u²} = q(q³;q³)²(q¹²;q¹²)²/(q⁶;q⁶) — agent1 OPEN 27a-eta (OPEN_LEMMAS 137), at every coefficient.
  (R without 2-torsion, r₀ ≥ 1.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtaQuot

namespace LibEtaQuotQ
open DetChain LibRing LibSum LibSemi LibInt LibTPoly LibTPChar LibQPoch LibJTPFinite LibQBinom LibTPEval LibThetaSubst LibPentSubst
  LibJacobiSubst LibZSum LibZPow LibQuintTerm LibQuintCore LibEtaQuot

variable {R : Type} (K : CRing R) (r M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r + 1) = (tpR K M').zero)

theorem ev_castZ : ∀ x : Int, ev K r M' Y (castZ (tpR K r) x) = castZ (tpR K M') x
  | Int.ofNat n => ev_castN K r M' Y n
  | Int.negSucc n => by
    show ev K r M' Y ((tpR K r).neg (castN (tpR K r) (n + 1))) = (tpR K M').neg (castN (tpR K M') (n + 1))
    rw [ev_neg, ev_castN]

include hY in
theorem ev_qpg (x : TP R r) (m : Nat) : ev K r M' Y (qp (tpR K r) x m) = qp (tpR K M') (ev K r M' Y x) m := by
  unfold qp
  rw [ev_prodF K r M' Y hY]
  exact prodF_ext (tpR K M') _ _ (fun i => by
    show ev K r M' Y ((tpR K r).add (tpR K r).one ((tpR K r).neg (pw (tpR K r) x (i + 1))))
      = (tpR K M').add (tpR K M').one ((tpR K M').neg (pw (tpR K M') (ev K r M' Y x) (i + 1)))
    rw [ev_add, ev_one, ev_neg, ev_pw K r M' Y hY]) m

include hY in
theorem ev_Wt (hr : 1 ≤ r) (n : Nat) :
    ev K r M' Y (Wt (tpR K r) (X K r) n) = Wt (tpR K M') Y n := by
  unfold Wt zs
  rw [ev_sum]
  exact sum_ext (toSemi (tpR K M')) _ _ (fun i => by
    rw [ev_mul K r M' Y hY, ev_castZ, ev_pw K r M' Y hY, ev_X K r M' Y hY hr]) _

section Final
variable {R : Type} (K : CRing R)

/-- eta27_quot at any Y with Y^{2r₀+2} = 0. -/
theorem eta27_Y (r0 : Nat) (h1 : 1 ≤ r0) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) (M' : Nat) (Y : TP R M')
    (hY : pw (tpR K M') Y (r0 + r0 + 1 + 1) = (tpR K M').zero) :
    (tpR K M').mul
      ((tpR K M').mul (qp (tpR K M') Y ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))) (qp (tpR K M') Y ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))))
      ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 4) r0) (qp (tpR K M') (pw (tpR K M') Y 4) r0))
    = (tpR K M').mul (qp (tpR K M') (pw (tpR K M') Y 2) (r0 + r0 + 2 + r0)) (Wt (tpR K M') Y (r0 + r0 + 2 + 1)) := by
  have hr : 1 ≤ r0 + r0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h := congrArg (ev K (r0 + r0 + 1) M' Y) (eta27_quot K r0 h1 h2)
  rw [ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_qpg K _ M' Y hY, ev_qpg K _ M' Y hY,
    ev_mul K _ M' Y hY, ev_qpg K _ M' Y hY, ev_Wt K _ M' Y hY hr, ev_pw K _ M' Y hY, ev_pw K _ M' Y hY, ev_X K _ M' Y hY hr] at h
  exact h

def A1 (M' : Nat) (n : Nat) : TP R M' :=
  zs (tpR K M') (fun t => (tpR K M').mul (castZ (tpR K M') (3 * t + 1)) (pw (tpR K M') (X K M') (sqN (3 * t + 1)))) n

theorem sq_eq (t : Int) : sqN (3 * t + 1) = 3 * A0 t + 1 := by
  apply nat_eq
  show Int.ofNat (sqN (3 * t + 1)) = 3 * Int.ofNat (A0 t) + 1
  rw [c_sqN, c_A0]; lib_int

/-- **A1 = Σ_{u≡1 (3)} u q^{u²} = q(q³;q³)²(q¹²;q¹²)²/(q⁶;q⁶)** in R[q]/(q^{M'+1}), M' < 6r₀ + 6 (no 2-torsion). -/
theorem eta27_q (r0 : Nat) (h1 : 1 ≤ r0) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) (M' : Nat) (hM : M' < 3 * (r0 + r0 + 1 + 1)) :
    (tpR K M').mul (X K M')
      ((tpR K M').mul
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
          (qp (tpR K M') (pw (tpR K M') (X K M') 3) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))))
        ((tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0) (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 4) r0)))
    = (tpR K M').mul (qp (tpR K M') (pw (tpR K M') (pw (tpR K M') (X K M') 3) 2) (r0 + r0 + 2 + r0)) (A1 K M' (r0 + r0 + 2 + 1)) := by
  have hY : pw (tpR K M') (pw (tpR K M') (X K M') 3) (r0 + r0 + 1 + 1) = (tpR K M').zero := by
    rw [LibMacMahon.pw_pw]; exact X_pow_high K M' _ hM
  rw [eta27_Y K r0 h1 h2 M' _ hY]
  unfold Wt A1 zs
  rw [show ∀ a b c : TP R M', (tpR K M').mul a ((tpR K M').mul b c) = (tpR K M').mul b ((tpR K M').mul a c) from fun a b c => by lib_ring]
  refine congrArg ((tpR K M').mul _) ((mul_sum (toSemi (tpR K M')) _ _ _).trans (sum_ext (toSemi (tpR K M')) _ _ (fun i => ?_) _))
  show (tpR K M').mul (X K M') ((tpR K M').mul (castZ (tpR K M') (3 * (Int.ofNat i - Int.ofNat (r0 + r0 + 2 + 1)) + 1))
      (pw (tpR K M') (pw (tpR K M') (X K M') 3) (A0 (Int.ofNat i - Int.ofNat (r0 + r0 + 2 + 1)))))
    = (tpR K M').mul (castZ (tpR K M') (3 * (Int.ofNat i - Int.ofNat (r0 + r0 + 2 + 1)) + 1))
        (pw (tpR K M') (X K M') (sqN (3 * (Int.ofNat i - Int.ofNat (r0 + r0 + 2 + 1)) + 1)))
  rw [LibMacMahon.pw_pw, sq_eq, LibLucasDbl.pw_add' (tpR K M') (X K M') (3 * A0 _) 1]
  show _ = (tpR K M').mul _ ((tpR K M').mul _ ((tpR K M').mul (tpR K M').one (X K M')))
  lib_ring

end Final

end LibEtaQuotQ

#print axioms LibEtaQuotQ.ev_castZ
#print axioms LibEtaQuotQ.ev_qpg
#print axioms LibEtaQuotQ.ev_Wt
#print axioms LibEtaQuotQ.eta27_Y
#print axioms LibEtaQuotQ.eta27_q

#print axioms LibEtaQuotQ.sq_eq
