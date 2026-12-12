/-
  lib/Theta2Mom4.lean — T46 shared library (G962): closed form of the fourth moment Σ (k²+k)² q^{k²+k} of θ₂ (truncated version).

    theta2_mom4   (under the hypotheses of Theta2LogDeriv) Σ_{k≤K₀} (k²+k)² q^{k²+k} + Σ_{k<K₀} (2tri(k+1))² q^{2tri(k+1)} = Θ₂·(L₂² + δL₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta2LogDeriv
import lib.TPDeriv2

namespace LibTheta2Mom4
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibTPDeriv LibTPLogDeriv
  LibTheta2Ring LibTheta2LogDeriv LibTPDeriv2

variable {R : Type} (K : CRing R)

theorem theta2_mom4 (r0 K0 Rp : Nat) (hK2 : r0 + r0 + 1 < tri K0 + tri K0 + (K0 + K0)) (hR : Rp + K0 ≤ r0 + r0 + 1)
    (v u w : Nat → TP R Rp)
    (hv : ∀ i, (tpR K Rp).mul (sub (tpR K Rp) (tpR K Rp).one (pw (tpR K Rp) ((tpR K Rp).mul (X K Rp) (X K Rp)) (i + 1))) (v i) = (tpR K Rp).one)
    (hu : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n + 2))) (u n) = (tpR K Rp).one)
    (hw : ∀ n, (tpR K Rp).mul ((tpR K Rp).add (tpR K Rp).one (pw (tpR K Rp) (X K Rp) (n + n))) (w n) = (tpR K Rp).one) :
    let T := tpR K Rp
    let Θ := T.mul (qp T (T.mul (X K Rp) (X K Rp)) ((K0 + r0) + (K0 + r0)))
      (T.mul (prodF T (fun n => T.add T.one (pw T (X K Rp) (n + n + 2))) (K0 + r0)) (prodF T (fun n => T.add T.one (pw T (X K Rp) (n + n))) (K0 + r0)))
    let L := T.add (sum (toSemi T) (fun i => T.mul (dlt K Rp (sub T T.one (pw T (T.mul (X K Rp) (X K Rp)) (i + 1)))) (v i)) (rng ((K0 + r0) + (K0 + r0))))
      (T.add (sum (toSemi T) (fun n => T.mul (T.mul (iota K Rp (castN K (n + n + 2))) (pw T (X K Rp) (n + n + 2))) (u n)) (rng (K0 + r0)))
        (sum (toSemi T) (fun n => T.mul (T.mul (iota K Rp (castN K (n + n))) (pw T (X K Rp) (n + n))) (w n)) (rng (K0 + r0))))
    T.add (sum (toSemi T) (fun k => T.mul (iota K Rp (K.mul (castN K (k * k + k)) (castN K (k * k + k)))) (pw T (X K Rp) (k * k + k))) (rng (K0 + 1)))
        (sum (toSemi T) (fun k => T.mul (iota K Rp (K.mul (castN K (tri (k + 1) + tri (k + 1))) (castN K (tri (k + 1) + tri (k + 1))))) (pw T (X K Rp) (tri (k + 1) + tri (k + 1)))) (rng K0))
      = T.mul Θ (T.add (T.mul L L) (dlt K Rp L)) := by
  intro T Θ L
  have hθ := theta2_ring K r0 K0 Rp hK2 hR
  have hlog := theta2_logderiv K r0 K0 Rp hK2 hR v u w hv hu hw
  have hd1 : dlt K Rp Θ = T.mul Θ L := by
    show dlt K Rp (T.mul _ _) = _
    rw [hθ, dlt_add, dlt_sum, dlt_sum, sum_ext (toSemi T) _ _ (fun k => dlt_Xpow K Rp (k * k + k)),
      sum_ext (toSemi T) _ _ (fun k => dlt_Xpow K Rp (tri (k + 1) + tri (k + 1)))]
    exact hlog
  have h2 := dlt2_of_log K Rp Θ L hd1
  rw [← h2, hd1, ← hlog, dlt_add, dlt_sum, dlt_sum]
  have t : ∀ (m : Nat), dlt K Rp (T.mul (iota K Rp (castN K m)) (pw T (X K Rp) m))
      = T.mul (iota K Rp (K.mul (castN K m) (castN K m))) (pw T (X K Rp) m) := by
    intro m; rw [dlt_const_mul, dlt_Xpow, iota_mul]; lib_ring
  rw [sum_ext (toSemi T) _ _ (fun k => t (k * k + k)), sum_ext (toSemi T) _ _ (fun k => t (tri (k + 1) + tri (k + 1)))]

end LibTheta2Mom4

#print axioms LibTheta2Mom4.theta2_mom4
