/-
  lib/ThetaSubst.lean — T46 shared library (G928): transporting the theta product formula along q ↦ Y (Y^{2r₀+2} = 0, e.g. Y = X⁴).

    ev_one, ev_X, ev_neg, ev_pw, ev_prodF, ev_qp    evaluation and 1, X, sign, powers, products
    theta_subst   at Y (Y^{2r₀+2} = 0) in R[X]/(X^{M′+1})
                  (Y²;Y²)_{2N}·Π_{n<N}(1 + c Y^{2n+1})² = Σ_{k≤K₀} cᵏ Y^{k²} + Σ_{k<K₀} c^{k+1} Y^{(k+1)²}    (c = ι(c₀), c₀² = 1)
  For Y = X⁴, θ(c; Q⁴) = Σ cᵏ Q^{4k²} (Σ Q^{d²} over even d = 2k) — the A_p side of agent3 G44d. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPThetaTP
import lib.TPEval

namespace LibThetaSubst
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQBinom LibJTPFinite LibQPoch LibQVander LibTPEval LibJTPThetaTP LibNewton LibCvAlg

section Basic
variable {R : Type} (K : CRing R) (M M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (M + 1) = (tpR K M').zero)

theorem ev_iota (c : R) : ev K M M' Y (iota K M c) = iota K M' c := by
  unfold ev
  rw [sum_head (tpR K M') _ M]
  have hz : sum (toSemi (tpR K M')) (fun j => (tpR K M').mul (iota K M' (coeff K M (iota K M c) (j + 1))) (pw (tpR K M') Y (j + 1))) (rng M)
      = (tpR K M').zero := by
    rw [sum_ext_mem (toSemi (tpR K M')) _ (fun _ => (tpR K M').zero) _ (fun j hj => by
      show (tpR K M').mul (iota K M' (coeff K M (build M (dl K c)) (j + 1))) _ = _
      rw [coeff_build K M _ (j + 1) (LibBinom.mem_rng hj)]
      show (tpR K M').mul (iota K M' K.zero) _ = _
      rw [iota_zero]; lib_ring)]
    exact sum_zero (toSemi (tpR K M')) _
  rw [hz]
  show (tpR K M').add ((tpR K M').mul (iota K M' (coeff K M (build M (dl K c)) 0)) (tpR K M').one) (tpR K M').zero = _
  rw [coeff_build K M _ 0 (Nat.zero_le M)]
  show (tpR K M').add ((tpR K M').mul (iota K M' c) (tpR K M').one) (tpR K M').zero = _
  lib_ring

theorem ev_one : ev K M M' Y (tpR K M).one = (tpR K M').one := ev_iota K M M' Y K.one

include hY in
theorem ev_X (hM : 1 ≤ M) : ev K M M' Y (X K M) = Y := by
  have h := ev_X_mul K M M' Y hY (tpR K M).one
  rw [(tpR K M).mul_comm, (tpR K M).one_mul, ev_one] at h
  rw [h]; lib_ring

include hY in
theorem ev_pw (A : TP R M) : ∀ n, ev K M M' Y (pw (tpR K M) A n) = pw (tpR K M') (ev K M M' Y A) n
  | 0 => ev_one K M M' Y
  | n + 1 => by
    show ev K M M' Y ((tpR K M).mul (pw (tpR K M) A n) A) = (tpR K M').mul _ _
    rw [ev_mul K M M' Y hY, ev_pw A n]

theorem ev_neg (A : TP R M) : ev K M M' Y ((tpR K M).neg A) = (tpR K M').neg (ev K M M' Y A) := by
  have e : (tpR K M).neg A = (tpR K M).mul (iota K M (K.neg K.one)) A := by
    rw [iota_neg, iota_one]; lib_ring
  rw [e, ev_iota_mul, iota_neg, iota_one]; lib_ring

include hY in
theorem ev_prodF (f : Nat → TP R M) : ∀ n, ev K M M' Y (prodF (tpR K M) f n) = prodF (tpR K M') (fun i => ev K M M' Y (f i)) n
  | 0 => ev_one K M M' Y
  | n + 1 => by
    show ev K M M' Y ((tpR K M).mul (prodF (tpR K M) f n) (f n)) = (tpR K M').mul _ _
    rw [ev_mul K M M' Y hY, ev_prodF f n]

end Basic

section Main
variable {R : Type} (K : CRing R) (r0 M' : Nat) (Y : TP R M') (hY : pw (tpR K M') Y (r0 + r0 + 1 + 1) = (tpR K M').zero)

include hY in
/-- **Substitution version of the theta product formula.** -/
theorem theta_subst (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (c0 : R) (hc0 : K.mul c0 c0 = K.one) :
    (tpR K M').mul (qp (tpR K M') ((tpR K M').mul Y Y) ((K0 + r0) + (K0 + r0)))
      (prodF (tpR K M') (fun n => (tpR K M').mul
        ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0)))
        ((tpR K M').add (tpR K M').one ((tpR K M').mul (pw (tpR K M') Y (n + n + 1)) (iota K M' c0)))) (K0 + r0))
    = (tpR K M').add
        (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (iota K M' c0) k) (pw (tpR K M') Y (k * k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K M')) (fun k => (tpR K M').mul (pw (tpR K M') (iota K M' c0) (k + 1)) (pw (tpR K M') Y ((k + 1) * (k + 1)))) (rng K0)) := by
  have hc : (tpR K (r0 + r0 + 1)).mul (iota K (r0 + r0 + 1) c0) (iota K (r0 + r0 + 1) c0) = (tpR K (r0 + r0 + 1)).one := by
    rw [← iota_mul, hc0]; rfl
  have h := congrArg (ev K (r0 + r0 + 1) M' Y) (theta_c K r0 K0 hK (iota K (r0 + r0 + 1) c0) hc)
  have hX := ev_X K (r0 + r0 + 1) M' Y hY (Nat.succ_le_succ (Nat.zero_le _))
  unfold qp at h ⊢
  rw [ev_mul K _ M' Y hY, ev_prodF K _ M' Y hY, ev_prodF K _ M' Y hY, ev_add, ev_sum, ev_sum] at h
  -- factor by factor and term by term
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
  have t1 : ∀ k, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (iota K (r0 + r0 + 1) c0) k) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k)))
      = (tpR K M').mul (pw (tpR K M') (iota K M' c0) k) (pw (tpR K M') Y (k * k)) := by
    intro k
    rw [ev_mul K _ M' Y hY, ev_pw K _ M' Y hY, ev_pw K _ M' Y hY, hX, ev_iota]
  have t2 : ∀ k, ev K (r0 + r0 + 1) M' Y ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (iota K (r0 + r0 + 1) c0) (k + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((k + 1) * (k + 1))))
      = (tpR K M').mul (pw (tpR K M') (iota K M' c0) (k + 1)) (pw (tpR K M') Y ((k + 1) * (k + 1))) := fun k => t1 (k + 1)
  rw [prodF_ext (tpR K M') _ _ f1, prodF_ext (tpR K M') _ _ f2, sum_ext (toSemi (tpR K M')) _ _ t1, sum_ext (toSemi (tpR K M')) _ _ t2] at h
  exact h

end Main

end LibThetaSubst

#print axioms LibThetaSubst.ev_iota
#print axioms LibThetaSubst.ev_X
#print axioms LibThetaSubst.ev_pw
#print axioms LibThetaSubst.ev_neg
#print axioms LibThetaSubst.ev_prodF
#print axioms LibThetaSubst.theta_subst

#print axioms LibThetaSubst.ev_one
