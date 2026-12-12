/-
  lib/Theta4.lean — T46 shared library (G961): closed form of the fourth moment Σ k⁴cᵏq^{k²} of θ(c) (truncated version).

    theta4   (under the hypotheses of ThetaLogDeriv) Σ_{k≤K₀} k⁴cᵏq^{k²} + Σ_{k<K₀} (k+1)⁴c^{k+1}q^{(k+1)²} = θ·(L·L + δL)
             θ = (q²;q²)_{2N}Π(1 + cq^{2n+1})², L = Σ δ(1 − q^{2i+2})v_i + Σ (2n+1)c q^{2n+1}(u_n + u_n)   (δθ = θL)
  (Variance side of the heat kernel.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaLogDeriv
import lib.TPDeriv2

namespace LibTheta4
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibJTPThetaTP LibTPDeriv LibTPLogDeriv
  LibThetaLogDeriv LibTPDeriv2 LibQVander

variable {R : Type} (K : CRing R) (r0 : Nat)

theorem theta4 (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (c0 : R) (hc0 : K.mul c0 c0 = K.one)
    (v u : Nat → TP R (r0 + r0 + 1))
    (hv : ∀ i, (tpR K (r0 + r0 + 1)).mul (sub (tpR K (r0 + r0 + 1)) (tpR K (r0 + r0 + 1)).one (pw (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1))) (v i) = (tpR K (r0 + r0 + 1)).one)
    (hu : ∀ n, (tpR K (r0 + r0 + 1)).mul ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) (u n) = (tpR K (r0 + r0 + 1)).one) :
    let T := tpR K (r0 + r0 + 1)
    let Θ := T.mul (qp T (T.mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
      (prodF T (fun n => T.mul (T.add T.one (T.mul (pw T (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0))) (T.add T.one (T.mul (pw T (X K (r0 + r0 + 1)) (n + n + 1)) (iota K (r0 + r0 + 1) c0)))) (K0 + r0))
    let L := T.add (sum (toSemi T) (fun i => T.mul (dlt K (r0 + r0 + 1) (sub T T.one (pw T (T.mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) (i + 1)))) (v i)) (rng ((K0 + r0) + (K0 + r0))))
      (sum (toSemi T) (fun n => T.mul (T.mul (iota K (r0 + r0 + 1) (K.mul (castN K (n + n + 1)) c0)) (pw T (X K (r0 + r0 + 1)) (n + n + 1))) (T.add (u n) (u n))) (rng (K0 + r0)))
    T.add (sum (toSemi T) (fun k => T.mul (iota K (r0 + r0 + 1) (K.mul (castN K (k * k)) (K.mul (castN K (k * k)) (pw K c0 k)))) (pw T (X K (r0 + r0 + 1)) (k * k))) (rng (K0 + 1)))
        (sum (toSemi T) (fun k => T.mul (iota K (r0 + r0 + 1) (K.mul (castN K ((k + 1) * (k + 1))) (K.mul (castN K ((k + 1) * (k + 1))) (pw K c0 (k + 1))))) (pw T (X K (r0 + r0 + 1)) ((k + 1) * (k + 1)))) (rng K0))
      = T.mul Θ (T.add (T.mul L L) (dlt K (r0 + r0 + 1) L)) := by
  intro T Θ L
  have hc : T.mul (iota K (r0 + r0 + 1) c0) (iota K (r0 + r0 + 1) c0) = T.one := by rw [← iota_mul, hc0]; rfl
  have hθ := theta_c K r0 K0 hK (iota K (r0 + r0 + 1) c0) hc
  have hlog := theta_logderiv K r0 K0 hK c0 hc0 v u hv hu
  -- δΘ = left sum = ΘL
  have hd1 : dlt K (r0 + r0 + 1) Θ = T.mul Θ L := by
    show dlt K (r0 + r0 + 1) (T.mul _ _) = _
    rw [hθ, dlt_add, dlt_sum, dlt_sum, sum_ext (toSemi T) _ _ (fun k => dlt_cXpow K r0 c0 k (k * k)),
      sum_ext (toSemi T) _ _ (fun k => dlt_cXpow K r0 c0 (k + 1) ((k + 1) * (k + 1)))]
    exact hlog
  have h2 := dlt2_of_log K (r0 + r0 + 1) Θ L hd1
  rw [← h2, hd1, ← hlog, dlt_add, dlt_sum, dlt_sum]
  have t : ∀ (m : Nat) (a : R), dlt K (r0 + r0 + 1) (T.mul (iota K (r0 + r0 + 1) a) (pw T (X K (r0 + r0 + 1)) m))
      = T.mul (iota K (r0 + r0 + 1) (K.mul (castN K m) a)) (pw T (X K (r0 + r0 + 1)) m) := by
    intro m a; rw [dlt_const_mul, dlt_Xpow, iota_mul]; lib_ring
  rw [sum_ext (toSemi T) _ _ (fun k => t (k * k) _), sum_ext (toSemi T) _ _ (fun k => t ((k + 1) * (k + 1)) _)]

end LibTheta4

#print axioms LibTheta4.theta4
