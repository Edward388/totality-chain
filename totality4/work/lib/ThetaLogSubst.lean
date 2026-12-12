/-
  lib/ThetaLogSubst.lean — T46 shared library (G929): substituted version of the closed form of the θ log-derivative (Y^{2r₀+2} = 0, e.g. Y = X⁴).

    ev_inv            uv = 1 ⇒ ev(u)·ev(v) = 1
    theta_log_subst   Σ_{k≤K₀} k²cᵏY^{k²} + Σ_{k<K₀} (k+1)²c^{k+1}Y^{(k+1)²}
                        = θ(c;Y)·(Σ_{i<2N} ev(δ(1 − q^{2i+2}))·ev(v_i) + Σ_{n<N} (2n+1)c Y^{2n+1}·(ev u_n + ev u_n))
  (Y = X⁴: Σ k² cᵏ Q^{4k²}, the even side of B_p in agent3 G44d.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaLogDeriv
import lib.ThetaSubst

namespace LibThetaLogSubst
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQBinom LibJTPFinite LibQPoch LibQVander LibTPEval LibThetaSubst
  LibThetaLogDeriv LibTPDeriv

variable {R : Type} (K : CRing R) (r0 M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r0 + r0 + 1 + 1) = (tpR K M').zero)

include hY in
theorem ev_inv (u v : TP R (r0 + r0 + 1)) (h : (tpR K (r0 + r0 + 1)).mul u v = (tpR K (r0 + r0 + 1)).one) :
    (tpR K M').mul (ev K (r0 + r0 + 1) M' Y u) (ev K (r0 + r0 + 1) M' Y v) = (tpR K M').one := by
  rw [← ev_mul K _ M' Y hY, h, ev_one]

include hY in
/-- **Substituted version of the log-derivative closed form.** -/
theorem theta_log_subst (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (c0 : R) (hc0 : K.mul c0 c0 = K.one)
    (v u : Nat → TP R (r0 + r0 + 1))
    (hv : ∀ i, (tpR K (r0 + r0 + 1)).mul (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))) (v i) = (tpR K (r0 + r0 + 1)).one)
    (hu : ∀ n, (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) (u n) = (tpR K (r0 + r0 + 1)).one) :
    (tpR K M').add (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (iota K M' (K.mul (castN K (k * k)) (pw K c0 k))) (pw (tpR K M') Y (k * k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (iota K M' (K.mul (castN K ((k + 1) * (k + 1))) (pw K c0 (k + 1)))) (pw (tpR K M') Y ((k + 1) * (k + 1)))) (rng K0))
      = (tpR K M').mul
          ((tpR K M').mul (qp (tpR K M') ((tpR K M').mul Y Y) ((K0 + r0) + (K0 + r0)))
            (prodF (tpR K M') (fun n => (tpR K M').mul ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0)))
              ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0)))) (K0 + r0)))
          ((tpR K M').add
            (sum (toSemi (tpR K M')) (fun i => (tpR K M').mul (ev K (r0 + r0 + 1) M' Y (dlt K (r0 + r0 + 1) (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))))) (ev K (r0 + r0 + 1) M' Y (v i))) (rng ((K0 + r0) + (K0 + r0))))
            (sum (toSemi (tpR K M')) (fun n => (tpR K M').mul ((tpR K M').mul (iota K M' (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K M') Y (n + n + 1)))
              ((tpR K M').add (ev K (r0 + r0 + 1) M' Y (u n)) (ev K (r0 + r0 + 1) M' Y (u n)))) (rng (K0 + r0)))) := by
  have h := congrArg (ev K (r0 + r0 + 1) M' Y) (theta_logderiv K r0 K0 hK c0 hc0 v u hv hu)
  have hX := ev_X K (r0 + r0 + 1) M' Y hY (Nat.succ_le_succ (Nat.zero_le _))
  unfold qp at h ⊢
  rw [ev_add, ev_sum, ev_sum, ev_mul K _ M' Y hY, ev_mul K _ M' Y hY, ev_prodF K _ M' Y hY, ev_prodF K _ M' Y hY, ev_add, ev_sum, ev_sum] at h
  have l1 : ∀ k, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul (iota K (r0 + r0 + 1) (K.mul (castN K (k * k)) (pw K c0 k))) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k)))
      = (tpR K M').mul (iota K M' (K.mul (castN K (k * k)) (pw K c0 k))) (pw (tpR K M') Y (k * k)) := by
    intro k; rw [ev_iota_mul, ev_pw K _ M' Y hY, hX]
  have l2 : ∀ k, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul (iota K (r0 + r0 + 1) (K.mul (castN K ((k + 1) * (k + 1))) (pw K c0 (k + 1)))) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((k + 1) * (k + 1))))
      = (tpR K M').mul (iota K M' (K.mul (castN K ((k + 1) * (k + 1))) (pw K c0 (k + 1)))) (pw (tpR K M') Y ((k + 1) * (k + 1))) := fun k => l1 (k + 1)
  have f1 : ∀ i, ev K (r0 + r0 + 1) M' Y (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one
        (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1)))
      = sub (tpR K M') (tpR K M').one (pw (tpR K M') ((tpR K M').mul Y Y) (i + 1)) := by
    intro i
    show ev K _ M' Y ((tpR K _).add _ ((tpR K _).neg _)) = (tpR K M').add _ ((tpR K M').neg _)
    rw [ev_add, ev_one, ev_neg, ev_pw K _ M' Y hY, ev_mul K _ M' Y hY, hX]
  have f2 : ∀ n, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)))
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))))
      = (tpR K M').mul
        ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0)))
        ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0))) := by
    intro n
    rw [ev_mul K _ M' Y hY, ev_add, ev_one, ev_mul K _ M' Y hY, ev_pw K _ M' Y hY, hX, ev_iota]
  have s1 : ∀ i, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul (dlt K (r0 + r0 + 1) (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1)))) (v i))
      = (tpR K M').mul (ev K (r0 + r0 + 1) M' Y (dlt K (r0 + r0 + 1) (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))))) (ev K (r0 + r0 + 1) M' Y (v i)) :=
    fun i => ev_mul K _ M' Y hY _ _
  have s2 : ∀ n, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).mul (iota K (r0 + r0 + 1) (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)))
        ((tpR K (r0 + r0 + 1)).add (u n) (u n)))
      = (tpR K M').mul ((tpR K M').mul (iota K M' (K.mul (castN K (n + n + 1)) c0)) (pw (tpR K M') Y (n + n + 1)))
        ((tpR K M').add (ev K (r0 + r0 + 1) M' Y (u n)) (ev K (r0 + r0 + 1) M' Y (u n))) := by
    intro n
    rw [ev_mul K _ M' Y hY, ev_iota_mul, ev_pw K _ M' Y hY, hX, ev_add]
  rw [sum_ext (toSemi (tpR K M')) _ _ l1, sum_ext (toSemi (tpR K M')) _ _ l2, prodF_ext (tpR K M') _ _ f1, prodF_ext (tpR K M') _ _ f2,
    sum_ext (toSemi (tpR K M')) _ _ s1, sum_ext (toSemi (tpR K M')) _ _ s2] at h
  exact h

end LibThetaLogSubst

#print axioms LibThetaLogSubst.ev_inv
#print axioms LibThetaLogSubst.theta_log_subst
