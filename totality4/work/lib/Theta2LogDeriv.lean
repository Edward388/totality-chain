/-
  lib/Theta2LogDeriv.lean — T46 shared library (G941): closed form of the log-derivative of the θ₂ product formula (truncated ring, Euler derivative δ = q∂_q).

    theta2_logderiv   in R[q]/(q^{R′+1}) (R′ + K₀ ≤ 2r₀+1, 2r₀+1 < K₀(K₀+1)), with inverses v_i(1 − q^{2i+2}) = 1, u_n(1 + q^{2n+2}) = 1, w_n(1 + q^{2n}) = 1:
      Σ_{k≤K₀} (k²+k) q^{k²+k} + Σ_{k<K₀} 2tri(k+1) q^{2tri(k+1)}
        = θ₂ · ( Σ_{i<2N} δ(1 − q^{2i+2})·v_i + Σ_{n<N} (2n+2) q^{2n+2} u_n + Σ_{n<N} (2n) q^{2n} w_n )
    θ₂ = (q²;q²)_{2N} Π_{n<N}(1+q^{2n+2})(1+q^{2n}).   (the odd side of B_p in agent3 G44d: Σ d² Q^{d²}, d odd.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2Ring
import lib.TPLogDeriv

namespace LibTheta2LogDeriv
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPDeriv LibTPLogDeriv LibTheta2Ring

variable {R : Type} (K : CRing R)

theorem dlt_one_add_Xpow (N m : Nat) :
    dlt K N ((tpR K N).add (tpR K N).one (pw (tpR K N) (X K N) m)) = (tpR K N).mul (iota K N (castN K m)) (pw (tpR K N) (X K N) m) := by
  rw [dlt_add, dlt_one, dlt_Xpow]; lib_ring

theorem theta2_logderiv (r0 K0 Rp : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (hR : Rp + K0 ≤ r0 + r0 + 1)
    (v u w : Nat → TP R Rp)
    (hv : ∀ i, (tpR K Rp).mul (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))) (v i) = (tpR K Rp).one)
    (hu : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n + 2))) (u n) = (tpR K Rp).one)
    (hw : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n))) (w n) = (tpR K Rp).one) :
    (tpR K Rp).add (sum (toSemi (tpR K Rp)) (fun k => (tpR K Rp).mul (iota K Rp (castN K (k * k + k))) (pw (tpR K Rp) (X K Rp) (k * k + k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K Rp)) (fun k => (tpR K Rp).mul (iota K Rp (castN K (tri (k + 1) + tri (k + 1)))) (pw (tpR K Rp) (X K Rp) (tri (k + 1) + tri (k + 1)))) (rng K0))
      = (tpR K Rp).mul
          ((tpR K Rp).mul (qp (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) ((K0 + r0) + (K0 + r0)))
            ((tpR K Rp).mul (prodF (tpR K Rp) (fun n => (tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n + 2))) (K0 + r0))
              (prodF (tpR K Rp) (fun n => (tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n))) (K0 + r0))))
          ((tpR K Rp).add (sum (toSemi (tpR K Rp)) (fun i => (tpR K Rp).mul (dlt K Rp (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1)))) (v i)) (rng ((K0 + r0) + (K0 + r0))))
            ((tpR K Rp).add (sum (toSemi (tpR K Rp)) (fun n => (tpR K Rp).mul ((tpR K Rp).mul (iota K Rp (castN K (n + n + 2))) (pw (tpR K Rp) (X K Rp) (n + n + 2))) (u n)) (rng (K0 + r0)))
              (sum (toSemi (tpR K Rp)) (fun n => (tpR K Rp).mul ((tpR K Rp).mul (iota K Rp (castN K (n + n))) (pw (tpR K Rp) (X K Rp) (n + n))) (w n)) (rng (K0 + r0))))) := by
  have h := congrArg (dlt K Rp) (theta2_ring K r0 K0 Rp hK2 hR)
  rw [dlt_add, dlt_sum, dlt_sum] at h
  rw [sum_ext (toSemi (tpR K Rp)) _ _ (fun k => dlt_Xpow K Rp (k * k + k)), sum_ext (toSemi (tpR K Rp)) _ _ (fun k => dlt_Xpow K Rp (tri (k + 1) + tri (k + 1)))] at h
  rw [← h]
  unfold qp
  rw [dlt_mul, dlt_mul, dlt_prodF K Rp _ v hv, dlt_prodF K Rp _ u hu, dlt_prodF K Rp _ w hw]
  rw [sum_ext (toSemi (tpR K Rp)) (fun i => (tpR K Rp).mul (dlt K Rp ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (i + i + 2)))) (u i)) _
      (fun n => by rw [dlt_one_add_Xpow]),
    sum_ext (toSemi (tpR K Rp)) (fun i => (tpR K Rp).mul (dlt K Rp ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (i + i)))) (w i)) _
      (fun n => by rw [dlt_one_add_Xpow])]
  generalize prodF (tpR K Rp) (fun i => sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))) ((K0 + r0) + (K0 + r0)) = P1
  generalize prodF (tpR K Rp) (fun n => (tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n + 2))) (K0 + r0) = P2
  generalize prodF (tpR K Rp) (fun n => (tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n))) (K0 + r0) = P3
  lib_ring

end LibTheta2LogDeriv

#print axioms LibTheta2LogDeriv.dlt_one_add_Xpow
#print axioms LibTheta2LogDeriv.theta2_logderiv
