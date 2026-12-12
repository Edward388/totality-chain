/-
  ym/GaussCatalan — T45, H0 step 8: the SU(2) walk moments are Catalan numbers, matched to Gaussian moments.

    P_far          walks of m steps from s cannot reach t > m + s
    refl           reflection: P_m(0 → t) + C(m, a − 1) = C(m, a)     (m = t + 2a)
    ch_mid         C(2b+1, b+1) = C(2b+1, b)
    mom_fact       mom(2k) · k! · (k+1)! = (2k)!                     (mom(2k) = C_k, SU2Haar)
    fact_double    (2k)! = 2^k · k! · (2k−1)!!
    catalan_gauss  2^k · m(2k) = mom(2k) · (k+1)!
  so the moments C_k/4^k of tr U/2 under the SU(2) Haar measure are m(2k)/(2^k (k+1)!) = G(x₀^{2k}) / E|x|^{2k} on ℝ⁴.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussQuat

namespace GaussCatalan

open SU2Haar SU2CharExp Gauss

theorem addR : ∀ (c a b : Nat), a + c = b + c → a = b
  | 0, _, _, h => h
  | c + 1, a, b, h => addR c a b (Nat.succ.inj h)

def cp : Nat → Nat → Nat
  | _, 0 => 0
  | m, a + 1 => ch m a

theorem pascal_cp : ∀ m b, ch (m + 1) b = ch m b + cp m b
  | m, 0 => by rw [ch_zero_r, ch_zero_r]; rfl
  | m, b + 1 => by show ch m b + ch m (b + 1) = ch m (b + 1) + ch m b; rw [Nat.add_comm]

theorem dl_ne : ∀ s t, s < t → dl s t = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | s + 1, t + 1, h => dl_ne s t (Nat.lt_of_succ_lt_succ h)

theorem P_far : ∀ m s t, m + s < t → P m s t = 0
  | 0, s, t, h => dl_ne s t (by rw [Nat.zero_add] at h; exact h)
  | m + 1, 0, t, h => P_far m 1 t h
  | m + 1, s + 1, t, h => by
    show P m s t + P m (s + 2) t = 0
    have e1 : m + 1 + (s + 1) = m + s + 2 := by lib_nat
    have e2 : m + 1 + (s + 1) = m + (s + 2) := by lib_nat
    rw [P_far m s t (Nat.lt_of_le_of_lt (Nat.le_add_right (m + s) 2) (by rw [← e1]; exact h)),
      P_far m (s + 2) t (by rw [← e2]; exact h)]

theorem ch_mid (b : Nat) : ch (2 * b + 1) (b + 1) = ch (2 * b + 1) b := by
  have c1 := ch_fact _ (b + 1) b rfl
  have c2 := ch_fact _ b (b + 1) rfl
  have e1 : b + 1 + b = 2 * b + 1 := by lib_nat
  have e2 : b + (b + 1) = 2 * b + 1 := by lib_nat
  rw [e1] at c1; rw [e2] at c2
  have h := c2.trans c1.symm
  have pos : 0 < fact b * fact (b + 1) := Nat.mul_le_mul (fact_pos b) (fact_pos (b + 1))
  apply Nat.eq_of_mul_eq_mul_right pos
  generalize ch (2 * b + 1) (b + 1) = u at h ⊢
  generalize ch (2 * b + 1) b = v at h ⊢
  generalize fact b = p at h ⊢
  generalize fact (b + 1) = q at h ⊢
  calc u * (p * q) = u * p * q := by lib_nat
    _ = v * q * p := h
    _ = v * (p * q) := by lib_nat

/-- **Reflection principle** for walks on ℕ. -/
theorem refl : ∀ m a t, t + 2 * a = m → P m 0 t + cp m a = ch m a := by
  intro m
  induction m with
  | zero =>
    intro a t h
    cases a with
    | zero =>
      have ht : t = 0 := h
      subst ht; rfl
    | succ b => exact Nat.noConfusion h
  | succ m ih =>
    intro a t h
    cases t with
    | succ t' =>
      have h' : t' + 2 * a = m := Nat.succ.inj ((show t' + 2 * a + 1 = t' + 1 + 2 * a by lib_nat).trans h)
      rw [(last_step m 0).1 t']
      cases a with
      | zero =>
        have i0 := ih 0 t' h'
        have hm : t' = m := h'
        rw [P_far m 0 (t' + 2) (by rw [← hm]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self t'))]
        show P m 0 t' + 0 + 0 = ch (m + 1) 0
        rw [ch_zero_r]; rw [ch_zero_r] at i0; exact i0
      | succ b =>
        have i1 : P m 0 t' + ch m b = ch m (b + 1) := ih (b + 1) t' h'
        have i2 := ih b (t' + 2) (by rw [← h']; lib_nat)
        show P m 0 t' + P m 0 (t' + 2) + ch (m + 1) b = ch m b + ch m (b + 1)
        rw [pascal_cp m b]
        generalize P m 0 t' = x at i1 ⊢
        generalize P m 0 (t' + 2) = y at i2 ⊢
        generalize cp m b = w at i2 ⊢
        generalize ch m (b + 1) = v at i1 ⊢
        generalize ch m b = z at i1 i2 ⊢
        rw [← i1, ← i2]; lib_nat
    | zero =>
      cases a with
      | zero => exact Nat.noConfusion h
      | succ b =>
        have hm : m = 2 * b + 1 := Nat.succ.inj (h.symm.trans (show 0 + 2 * (b + 1) = 2 * b + 1 + 1 by lib_nat))
        rw [(last_step m 0).2]
        have i1 := ih b 1 (by rw [hm]; lib_nat)
        show P m 0 1 + ch (m + 1) b = ch m b + ch m (b + 1)
        rw [pascal_cp m b]
        have sy : ch m (b + 1) = ch m b := by rw [hm]; exact ch_mid b
        rw [sy]
        generalize P m 0 1 = x at i1 ⊢
        generalize cp m b = w at i1 ⊢
        generalize ch m b = z at i1 ⊢
        rw [← i1]; lib_nat

/-- **Catalan:** mom(2k) · k! · (k+1)! = (2k)!. -/
theorem mom_fact : ∀ k, mom (2 * k) * fact k * fact (k + 1) = fact (2 * k)
  | 0 => rfl
  | j + 1 => by
    have r := refl (2 * (j + 1)) (j + 1) 0 (by lib_nat)
    have A := ch_fact _ (j + 1) (j + 1) rfl
    have B := ch_fact _ (j + 2) j rfl
    have eA : j + 1 + (j + 1) = 2 * (j + 1) := by lib_nat
    have eB : j + 2 + j = 2 * (j + 1) := by lib_nat
    rw [eA] at A; rw [eB] at B
    show P (2 * (j + 1)) 0 0 * fact (j + 1) * fact (j + 1 + 1) = fact (2 * (j + 1))
    have r' : P (2 * (j + 1)) 0 0 + ch (2 * (j + 1)) j = ch (2 * (j + 1)) (j + 1) := r
    rw [← A]
    rw [← A, ← r'] at B
    show _ * (fact j * (j + 1)) * (fact j * (j + 1) * (j + 1 + 1)) = _ * (fact j * (j + 1)) * (fact j * (j + 1))
    change ch (2 * (j + 1)) j * (fact j * (j + 1) * (j + 1 + 1)) * fact j
      = (P (2 * (j + 1)) 0 0 + ch (2 * (j + 1)) j) * (fact j * (j + 1)) * (fact j * (j + 1)) at B
    rw [← r']
    generalize P (2 * (j + 1)) 0 0 = M at B ⊢
    generalize ch (2 * (j + 1)) j = c at B ⊢
    generalize fact j = x at B ⊢
    have hB : c * x * x * (j + 1) + c * x * x * (j + 1) * (j + 1)
        = M * x * x * (j + 1) * (j + 1) + c * x * x * (j + 1) * (j + 1) := by
      calc _ = c * (x * (j + 1) * (j + 1 + 1)) * x := by lib_nat
        _ = (M + c) * (x * (j + 1)) * (x * (j + 1)) := B
        _ = _ := by lib_nat
    have u := addR _ _ _ hB
    calc M * (x * (j + 1)) * (x * (j + 1) * (j + 1 + 1))
        = M * x * x * (j + 1) * (j + 1) + (M * x * x * (j + 1) * (j + 1)) * (j + 1) := by lib_nat
      _ = M * x * x * (j + 1) * (j + 1) + (c * x * x * (j + 1)) * (j + 1) := by rw [u]
      _ = (M + c) * (x * (j + 1)) * (x * (j + 1)) := by lib_nat

/-- (2k)! = 2^k · k! · (2k−1)!! -/
theorem fact_double : ∀ k, fact (2 * k) = 2 ^ k * fact k * gm (2 * k)
  | 0 => rfl
  | k + 1 => by
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by lib_nat
    rw [e]
    show fact (2 * k) * (2 * k + 1) * (2 * k + 1 + 1) = 2 ^ k * 2 * (fact k * (k + 1)) * ((2 * k + 1) * gm (2 * k))
    rw [fact_double k]
    generalize 2 ^ k = p
    generalize fact k = f
    generalize gm (2 * k) = g
    lib_nat

/-- **The Gaussian moments of ℝ⁴ reproduce the SU(2) walk moments:** 2^k · m(2k) = mom(2k) · (k+1)!. -/
theorem catalan_gauss (k : Nat) : 2 ^ k * gm (2 * k) = mom (2 * k) * fact (k + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos k)
  have h := (mom_fact k).trans (fact_double k)
  generalize mom (2 * k) = M at h ⊢
  generalize 2 ^ k = p at h ⊢
  generalize fact k = f at h ⊢
  generalize fact (k + 1) = g at h ⊢
  generalize gm (2 * k) = q at h ⊢
  calc p * q * f = p * f * q := by lib_nat
    _ = M * f * g := h.symm
    _ = M * g * f := by lib_nat

theorem catalan_check : 2 ^ 3 * gm 6 = mom 6 * SU2CharExp.fact 4 := by decide

end GaussCatalan

#print axioms GaussCatalan.refl
#print axioms GaussCatalan.mom_fact
#print axioms GaussCatalan.catalan_gauss
