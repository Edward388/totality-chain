/-
  lib/Theta2LogSubst.lean — T46 shared library (G942–G943): substituted version of the closed form of the θ₂ logarithmic derivative, and δ(X·A).

    dlt_X_mul          δ(X·A) = X·A + X·δA                       (the Q∂_Q side of Q·θ₂(Q⁴))
    theta2_log_subst   theta2_logderiv transported by ev_Y where Y^{R′+1} = 0 (e.g. Y = Q⁴)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2LogDeriv
import lib.ThetaSubst

namespace LibTheta2LogSubst
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPDeriv LibTPEval LibThetaSubst
  LibTheta2LogDeriv

variable {R : Type} (K : CRing R)

theorem dlt_X_mul (N : Nat) (A : TP R N) :
    dlt K N ((tpR K N).mul (X K N) A) = (tpR K N).add ((tpR K N).mul (X K N) A) ((tpR K N).mul (X K N) (dlt K N A)) := by
  have hX : X K N = pw (tpR K N) (X K N) 1 := by show _ = (tpR K N).mul (tpR K N).one (X K N); lib_ring
  rw [dlt_mul, hX, dlt_Xpow]
  show (tpR K N).add ((tpR K N).mul ((tpR K N).mul (iota K N (K.add K.one K.zero)) _) A) _ = _
  rw [show K.add K.one K.zero = K.one by lib_ring, iota_one]; lib_ring

theorem theta2_log_subst (r0 K0 Rp M'' : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (hR : Rp + K0 ≤ r0 + r0 + 1)
    (v u w : Nat → TP R Rp)
    (hv : ∀ i, (tpR K Rp).mul (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))) (v i) = (tpR K Rp).one)
    (hu : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n + 2))) (u n) = (tpR K Rp).one)
    (hw : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n))) (w n) = (tpR K Rp).one)
    (Y : TP R M'') (hY : pw (tpR K M'') Y (Rp + 1) = (tpR K M'').zero) (hR1 : 1 ≤ Rp) :
    (tpR K M'').add (sum (toSemi (tpR K M'')) (fun k => (tpR K M'').mul (iota K M'' (castN K (k * k + k))) (pw (tpR K M'') Y (k * k + k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K M'')) (fun k => (tpR K M'').mul (iota K M'' (castN K (tri (k + 1) + tri (k + 1)))) (pw (tpR K M'') Y (tri (k + 1) + tri (k + 1)))) (rng K0))
      = (tpR K M'').mul
          ((tpR K M'').mul (qp (tpR K M'') ((tpR K M'').mul Y Y) ((K0 + r0) + (K0 + r0)))
            ((tpR K M'').mul (prodF (tpR K M'') (fun n => (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n + 2))) (K0 + r0))
              (prodF (tpR K M'') (fun n => (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y (n + n))) (K0 + r0))))
          ((tpR K M'').add (sum (toSemi (tpR K M'')) (fun i => (tpR K M'').mul (ev K Rp M'' Y (dlt K Rp (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))))) (ev K Rp M'' Y (v i))) (rng ((K0 + r0) + (K0 + r0))))
            ((tpR K M'').add (sum (toSemi (tpR K M'')) (fun n => (tpR K M'').mul ((tpR K M'').mul (iota K M'' (castN K (n + n + 2))) (pw (tpR K M'') Y (n + n + 2))) (ev K Rp M'' Y (u n))) (rng (K0 + r0)))
              (sum (toSemi (tpR K M'')) (fun n => (tpR K M'').mul ((tpR K M'').mul (iota K M'' (castN K (n + n))) (pw (tpR K M'') Y (n + n))) (ev K Rp M'' Y (w n))) (rng (K0 + r0))))) := by
  have h := congrArg (ev K Rp M'' Y) (theta2_logderiv K r0 K0 Rp hK2 hR v u w hv hu hw)
  have hX := ev_X K Rp M'' Y hY hR1
  unfold qp at h ⊢
  rw [ev_add, ev_sum, ev_sum, ev_mul K _ M'' Y hY, ev_mul K _ M'' Y hY, ev_mul K _ M'' Y hY, ev_prodF K _ M'' Y hY,
    ev_prodF K _ M'' Y hY, ev_prodF K _ M'' Y hY, ev_add, ev_add, ev_sum, ev_sum, ev_sum] at h
  have l1 : ∀ m, ev K Rp M'' Y ((tpR K Rp).mul (iota K Rp (castN K m)) (pw (tpR K Rp) (X K Rp) m))
      = (tpR K M'').mul (iota K M'' (castN K m)) (pw (tpR K M'') Y m) := by
    intro m; rw [ev_iota_mul, ev_pw K _ M'' Y hY, hX]
  have f0 : ∀ i, ev K Rp M'' Y (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1)))
      = sub (tpR K M'') (tpR K M'').one (pw (tpR K M'') ((tpR K M'').mul Y Y) (i + 1)) := by
    intro i
    show ev K _ M'' Y ((tpR K _).add _ ((tpR K _).neg _)) = (tpR K M'').add _ ((tpR K M'').neg _)
    rw [ev_add, ev_one, ev_neg, ev_pw K _ M'' Y hY, ev_mul K _ M'' Y hY, hX]
  have f1 : ∀ m, ev K Rp M'' Y ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) m)) = (tpR K M'').add (tpR K M'').one (pw (tpR K M'') Y m) := by
    intro m; rw [ev_add, ev_one, ev_pw K _ M'' Y hY, hX]
  have s0 : ∀ i, ev K Rp M'' Y ((tpR K Rp).mul (dlt K Rp (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1)))) (v i))
      = (tpR K M'').mul (ev K Rp M'' Y (dlt K Rp (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))))) (ev K Rp M'' Y (v i)) :=
    fun i => ev_mul K _ M'' Y hY _ _
  have s1 : ∀ (m : Nat) (z : TP R Rp), ev K Rp M'' Y ((tpR K Rp).mul ((tpR K Rp).mul (iota K Rp (castN K m)) (pw (tpR K Rp) (X K Rp) m)) z)
      = (tpR K M'').mul ((tpR K M'').mul (iota K M'' (castN K m)) (pw (tpR K M'') Y m)) (ev K Rp M'' Y z) := by
    intro m z; rw [ev_mul K _ M'' Y hY, l1]
  rw [sum_ext (toSemi (tpR K M'')) _ _ (fun k => l1 (k * k + k)), sum_ext (toSemi (tpR K M'')) _ _ (fun k => l1 (tri (k + 1) + tri (k + 1))),
    prodF_ext (tpR K M'') _ _ f0, prodF_ext (tpR K M'') _ _ (fun n => f1 (n + n + 2)), prodF_ext (tpR K M'') _ _ (fun n => f1 (n + n)),
    sum_ext (toSemi (tpR K M'')) _ _ s0, sum_ext (toSemi (tpR K M'')) _ _ (fun n => s1 (n + n + 2) (u n)),
    sum_ext (toSemi (tpR K M'')) _ _ (fun n => s1 (n + n) (w n))] at h
  exact h

end LibTheta2LogSubst

#print axioms LibTheta2LogSubst.dlt_X_mul
#print axioms LibTheta2LogSubst.theta2_log_subst
