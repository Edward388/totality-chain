/-
  lang/StickL — T53, cycle 828 (step 4): **Stickelberger's divisibility for J(χ^t, χ^t) in ℓ-form**.
  p − 1 = ℓn, ψ_t(x) = x^(tn) (χ^t reduced modulo the prime P_t of ℤ[ζ_ℓ] above p):
    stick_lt   2t + 1 ≤ ℓ, 1 ≤ t, 1 ≤ n  ⇒  Σ_x ψ_t(x) ψ_t(1 − x) = 0            (P_t | J(χ^t, χ^t))
    stick_gt   ℓ = 2s + r, t = s + r (2t > ℓ), 1 ≤ s, r, n  ⇒  Σ_x ψ_t(x) ψ_t(1 − x) ≠ 0   (P_t ∤ J(χ^t, χ^t))
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.StickRed
import lib.Semi

namespace StickL

open FTAChain ZMod YMChain Frobenius

variable (J : Nat)

theorem stick_lt (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (l n t : Nat) (hp : J + 1 = l * n)
    (ht : 2 * t + 1 ≤ l) (h1 : 1 ≤ t) (hn : 1 ≤ n) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x (t * n))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (t * n)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  have hb : (2 * t + 1) * n ≤ J + 1 := by rw [hp]; exact Nat.mul_le_mul_right n ht
  have h2 : t * n + t * n + 1 ≤ J + 1 :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_left hn (t * n + t * n))) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hb)
  exact Stick1.jac_gen J hpr (t * n) (t * n) (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one t).symm) (Nat.mul_le_mul_left t hn)))
    (Nat.le_of_succ_le_succ h2)

theorem stick_gt (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (s r n : Nat) (hp : J + 1 = (2 * s + r) * n)
    (hs : 1 ≤ s) (_hr : 1 ≤ r) (hn : 1 ≤ n)
    (h0 : sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x ((s + r) * n))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) ((s + r) * n)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero) : False := by
  have hsplit : (s + r) * n = s * n + r * n := by lib_nat
  rw [hsplit] at h0
  have hak : s * n + r * n + s * n = J + 1 := by rw [hp]; lib_nat
  have ha : 1 ≤ s * n + r * n :=
    Nat.le_trans hs (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one s).symm) (Nat.mul_le_mul_left s hn)) (Nat.le_add_right _ _))
  -- r·n < (2s + r)·n = p − 1, since s·n ≥ 1
  have hsn : 1 ≤ s * n := Nat.le_trans hs (Nat.le_trans (Nat.le_of_eq (Nat.mul_one s).symm) (Nat.mul_le_mul_left s hn))
  have h5 : r * n + s * n + s * n = J + 1 := by rw [hp]; lib_nat
  have hl : r * n ≤ J := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hsn (r * n))
    (Nat.le_trans (Nat.le_add_right (r * n + s * n) (s * n)) (Nat.le_of_eq h5)))
  have hkl : s * n + r * n ≤ J + 1 := Nat.le_trans (Nat.le_add_right _ (s * n)) (Nat.le_of_eq hak)
  exact StickConv.conv_ne J hpr (s * n + r * n) (s * n) (r * n) ha hak hl hkl h0

/-- **general pair, vanishing side**: α + β + 1 ≤ ℓ ⇒ Σ_x x^(αn)(1 − x)^(βn) = 0 (P | J(χ^α, χ^β) when ⟨α/ℓ⟩ + ⟨β/ℓ⟩ < 1). -/
theorem stick_ab_lt (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (l n α β : Nat) (hp : J + 1 = l * n)
    (hab : α + β + 1 ≤ l) (h1 : 1 ≤ α) (hn : 1 ≤ n) :
    sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x (α * n))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) (β * n)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero := by
  have hb : (α + β + 1) * n ≤ J + 1 := by rw [hp]; exact Nat.mul_le_mul_right n hab
  have h2 : α * n + β * n + 1 ≤ J + 1 :=
    Nat.le_trans (Nat.add_le_add_left hn (α * n + β * n)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hb)
  exact Stick1.jac_gen J hpr (α * n) (β * n) (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one α).symm) (Nat.mul_le_mul_left α hn)))
    (Nat.le_of_succ_le_succ h2)

/-- **general pair, non-vanishing side**: ℓ = α + κ, β = κ + μ ≤ ℓ − 1 (so ℓ ≤ α + β < 2ℓ) ⇒ Σ_x x^(αn)(1 − x)^(βn) ≠ 0. -/
theorem stick_ab_ge (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (α κ μ n : Nat) (hp : J + 1 = (α + κ) * n)
    (h1 : 1 ≤ α) (hβ : κ + μ + 1 ≤ α + κ) (hn : 1 ≤ n)
    (h0 : sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x (α * n))
      (pw (ring (J + 1)) ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one) ((κ + μ) * n)))
      (CMInert.allZ (J + 1) (J + 1 + 1)) = (ring (J + 1)).zero) : False := by
  rw [show (κ + μ) * n = κ * n + μ * n by lib_nat] at h0
  have hak : α * n + κ * n = J + 1 := by rw [hp]; lib_nat
  have ha : 1 ≤ α * n := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one α).symm) (Nat.mul_le_mul_left α hn))
  have hb : (κ + μ + 1) * n ≤ J + 1 := by rw [hp]; exact Nat.mul_le_mul_right n hβ
  have hb' : κ * n + μ * n + 1 ≤ J + 1 :=
    Nat.le_trans (Nat.add_le_add_left hn (κ * n + μ * n)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hb)
  have hkl : κ * n + μ * n ≤ J + 1 := Nat.le_trans (Nat.le_succ _) hb'
  have hl : μ * n ≤ J := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (μ * n) (κ * n)) 1) hb')
  exact StickConv.conv_ne J hpr (α * n) (κ * n) (μ * n) ha hak hl hkl h0

end StickL

#print axioms StickL.stick_lt
#print axioms StickL.stick_gt
#print axioms StickL.stick_ab_lt
#print axioms StickL.stick_ab_ge
