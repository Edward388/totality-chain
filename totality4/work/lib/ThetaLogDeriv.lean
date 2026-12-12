/-
  lib/ThetaLogDeriv.lean — T46 shared library (G925d): closed form of Σ k² cᵏ q^{k²} (q∂_q log θ), truncated version. agent3 request (2).

  R[q]/(q^{2r₀+2}) with q = X, N = K₀ + r₀, (K₀+1)² > 2r₀+1, c = ι(c₀), c₀² = 1, inverses v_i·(1 − q^{2i+2}) = 1, u_n·(1 + c q^{2n+1}) = 1:
    theta_logderiv
      Σ_{k≤K₀} k² cᵏ q^{k²} + Σ_{k<K₀} (k+1)² c^{k+1} q^{(k+1)²}                      (= 2Σ_{k≥1} k² cᵏ q^{k²} = q∂_q θ(c))
        = θ · ( Σ_{i<2N} −(2i+2) q^{2i+2} v_i  +  Σ_{n<N} (2n+1) c q^{2n+1} (u_n + u_n) )
    θ = (q²;q²)_{2N} Π_{n<N}(1 + c q^{2n+1})² (= 1 + 2Σ cᵏ q^{k²}, JTPThetaTP).
  Inverses via TPInv.tinv (constant term 1). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPThetaTP
import lib.TPLogDeriv
import lib.QVander

namespace LibThetaLogDeriv
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibMacMahon LibQPoch LibJTPTrunc LibJTPSum
  LibJTPTheta LibJTPThetaTP LibTPDeriv LibTPLogDeriv LibQVander

variable {R : Type} (K : CRing R) (r0 : Nat)


theorem dlt_cXpow (c0 : R) (j m : Nat) :
    dlt K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (iota K (r0 + r0 + 1) c0) j) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) m)) = (tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K m) (pw K c0 j))) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) m) := by
  rw [← iota_pw K (r0 + r0 + 1) c0 j, dlt_const_mul, dlt_Xpow, iota_mul]; lib_ring

/-- **Closed form of the logarithmic derivative of θ.** -/
theorem theta_logderiv (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (c0 : R) (hc0 : K.mul c0 c0 = K.one)
    (v u : Nat → TP R (r0 + r0 + 1))
    (hv : ∀ i, (tpR K (r0 + r0 + 1)).mul (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))) (v i) = (tpR K (r0 + r0 + 1)).one)
    (hu : ∀ n, (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) (u n) = (tpR K (r0 + r0 + 1)).one) :
    (tpR K (r0 + r0 + 1)).add (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K (k * k)) (pw K c0 k))) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K ((k + 1) * (k + 1))) (pw K c0 (k + 1)))) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((k + 1) * (k + 1)))) (rng K0))
      = (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
            (prodF (tpR K (r0 + r0 + 1)) (fun n => (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)))) (K0 + r0)))
          ((tpR K (r0 + r0 + 1)).add (sum (toSemi (tpR K (r0 + r0 + 1))) (fun i => (tpR K (r0 + r0 + 1)).mul (dlt K (r0 + r0 + 1) (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1)))) (v i)) (rng ((K0 + r0) + (K0 + r0))))
            (sum (toSemi (tpR K (r0 + r0 + 1))) (fun n => (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1))) ((tpR K (r0 + r0 + 1)).add (u n) (u n))) (rng (K0 + r0)))) := by
  have hc : (tpR K (r0 + r0 + 1)).mul (iota K (r0 + r0 + 1) c0) (iota K (r0 + r0 + 1) c0) = (tpR K (r0 + r0 + 1)).one := by rw [← iota_mul, hc0]; rfl
  have hθ := theta_c K r0 K0 hK (iota K (r0 + r0 + 1) c0) hc
  have hd := congrArg (dlt K (r0 + r0 + 1)) hθ
  -- left: δ(Σ cᵏ X^{k²})
  rw [dlt_add, dlt_sum, dlt_sum] at hd
  rw [sum_ext (toSemi (tpR K (r0 + r0 + 1))) _ _ (fun k => dlt_cXpow K r0 c0 k (k * k)), sum_ext (toSemi (tpR K (r0 + r0 + 1))) _ _ (fun k => dlt_cXpow K r0 c0 (k + 1) ((k + 1) * (k + 1)))] at hd
  rw [← hd]
  -- right: δ(qp · Pc)
  unfold qp
  rw [dlt_mul]
  rw [dlt_prodF K (r0 + r0 + 1) _ v hv]
  have huu : ∀ n, (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))))
      ((tpR K (r0 + r0 + 1)).mul (u n) (u n)) = (tpR K (r0 + r0 + 1)).one := by
    intro n
    have h := hu n
    generalize (tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)) = a at h ⊢
    generalize u n = b at h ⊢
    have e : (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul a a) ((tpR K (r0 + r0 + 1)).mul b b) = (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul a b) ((tpR K (r0 + r0 + 1)).mul a b) := by lib_ring
    rw [e, h]; lib_ring
  rw [dlt_prodF K (r0 + r0 + 1) _ (fun n => (tpR K (r0 + r0 + 1)).mul (u n) (u n)) huu]
  -- term of the second sum: δ((1+a)(1+a))·u² = (2n+1)c X^{2n+1}·(u + u)
  have hterm : ∀ n, (tpR K (r0 + r0 + 1)).mul (dlt K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)))))
      ((tpR K (r0 + r0 + 1)).mul (u n) (u n)) = (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1))) ((tpR K (r0 + r0 + 1)).add (u n) (u n)) := by
    intro n
    have da : dlt K (r0 + r0 + 1) ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)))
        = (tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) := by
      rw [dlt_add, dlt_one, (tpR K (r0 + r0 + 1)).mul_comm (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) _) (iota K (r0 + r0 + 1) c0), dlt_const_mul, dlt_Xpow, iota_mul]; lib_ring
    rw [dlt_mul, da]
    have h := hu n
    generalize (tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)) = a at h ⊢
    generalize (tpR K (r0 + r0 + 1)).mul ((iota K (r0 + r0 + 1)) (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) = d
    generalize u n = b at h ⊢
    have e : (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add ((tpR K (r0 + r0 + 1)).mul d a) ((tpR K (r0 + r0 + 1)).mul a d)) ((tpR K (r0 + r0 + 1)).mul b b) = (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul d ((tpR K (r0 + r0 + 1)).add b b)) ((tpR K (r0 + r0 + 1)).mul a b) := by lib_ring
    rw [e, h]; lib_ring
  rw [sum_ext (toSemi (tpR K (r0 + r0 + 1))) _ _ hterm]
  generalize prodF (tpR K (r0 + r0 + 1)) (fun i => sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))) ((K0 + r0) + (K0 + r0)) = P
  lib_ring

end LibThetaLogDeriv

#print axioms LibThetaLogDeriv.dlt_cXpow
#print axioms LibThetaLogDeriv.theta_logderiv
