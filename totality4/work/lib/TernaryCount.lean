/-
  lib/TernaryCount.lean — T46 shared library, cycle 132: fast computation of representation numbers of ternary quadratic forms (= naive computation, proved).

    w z                  1 (z = 0), 2 (z > 0)   (sign weight)
    innerN c m r         Σ_{z<r} [c z² = m] w z            (naive)
    innerF c m r         check only z = isqrt (m / c)        (fast; m / c is the verified LibVal.qr)
    inner_eq             c > 0 ⇒ innerN = innerF
    Test: innerN = innerF at a few values by decide
  (Replacing the inner sum of totality2 bsd/Tunnell's cnt n b c (triple sum, linear isqrt; exceeds heartbeats on Mac) gives O(r³) → O(r² log).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ISqrt
import lib.Valuation
import lib.Burnside

namespace LibTern
open LibMod LibVal LibISqrt

def w (z : Nat) : Nat := cond (Nat.beq z 0) 1 2

def innerN (c m : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => innerN c m r + cond (Nat.beq (c * (r * r)) m) (w r) 0

def innerF (c m r : Nat) : Nat :=
  cond (Nat.beq (qr c m).2 0)
    (cond (Nat.beq (isqrt (qr c m).1 * isqrt (qr c m).1) (qr c m).1)
      (cond (Nat.blt (isqrt (qr c m).1) r) (w (isqrt (qr c m).1)) 0) 0) 0

theorem sq_inj {a b : Nat} (h : a * a = b * b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hl => exact absurd h (fun e => Nat.lt_irrefl _ (e ▸ Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hl) hl (Nat.lt_of_le_of_lt (Nat.zero_le a) hl)))
  | inr hg =>
    cases Nat.lt_or_eq_of_le hg with
    | inr he => exact he.symm
    | inl hl => exact absurd h.symm (fun e => Nat.lt_irrefl _ (e ▸ Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hl) hl (Nat.lt_of_le_of_lt (Nat.zero_le b) hl)))

/-- There is at most one z with c z² = m, and if it is out of range it is not in the sum. -/
theorem innerN_none (c m : Nat) (hc : 0 < c) : ∀ r, (∀ z, z < r → c * (z * z) ≠ m) → innerN c m r = 0
  | 0, _ => rfl
  | r + 1, h => by
    show innerN c m r + cond (Nat.beq (c * (r * r)) m) (w r) 0 = 0
    rw [innerN_none c m hc r (fun z hz => h z (Nat.lt_succ_of_lt hz))]
    cases hb : Nat.beq (c * (r * r)) m
    · rfl
    · exact absurd (LibMod.beq_true hb) (h r (Nat.lt_succ_self r))

theorem innerN_one (c m s : Nat) (hc : 0 < c) (hs : c * (s * s) = m) : ∀ r,
    innerN c m r = cond (Nat.blt s r) (w s) 0
  | 0 => by
    show 0 = cond (Nat.blt s 0) (w s) 0
    cases hb : Nat.blt s 0
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_succ_le_zero s)
  | r + 1 => by
    show innerN c m r + cond (Nat.beq (c * (r * r)) m) (w r) 0 = cond (Nat.blt s (r + 1)) (w s) 0
    rw [innerN_one c m s hc hs r]
    cases Nat.lt_or_ge s r with
    | inl hl =>
      have h1 : Nat.blt s r = true := Nat.ble_eq_true_of_le hl
      have h2 : Nat.blt s (r + 1) = true := Nat.ble_eq_true_of_le (Nat.lt_succ_of_lt hl)
      have h3 : Nat.beq (c * (r * r)) m = false := by
        cases hb : Nat.beq (c * (r * r)) m
        · rfl
        · exfalso
          have e := LibMod.beq_true hb
          rw [← hs] at e
          have := sq_inj (LibBurnside.nat_cancel hc (r * r) (s * s) (by rw [show r * r * c = c * (r * r) by lib_nat, e]; lib_nat))
          subst this; exact Nat.lt_irrefl _ hl
      rw [h1, h2, h3]; rfl
    | inr hg =>
      have h1 : Nat.blt s r = false := by
        cases hb : Nat.blt s r
        · rfl
        · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) hg) (Nat.lt_irrefl _)
      rw [h1]
      cases Nat.lt_or_eq_of_le hg with
      | inr he =>
        rw [← he]
        have h2 : Nat.blt r (r + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl _)
        have h3 : Nat.beq (c * (r * r)) m = true := by rw [he, hs]; exact LibMod.beq_self m
        rw [h2, h3]; show 0 + w r = w r; lib_nat
      | inl hl =>
        have h2 : Nat.blt s (r + 1) = false := by
          cases hb : Nat.blt s (r + 1)
          · rfl
          · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) hl) (Nat.lt_irrefl _)
        have h3 : Nat.beq (c * (r * r)) m = false := by
          cases hb : Nat.beq (c * (r * r)) m
          · rfl
          · exfalso
            have e := LibMod.beq_true hb
            rw [← hs] at e
            have := sq_inj (LibBurnside.nat_cancel hc (r * r) (s * s) (by rw [show r * r * c = c * (r * r) by lib_nat, e]; lib_nat))
            subst this; exact Nat.lt_irrefl _ hl
        rw [h2, h3]; rfl

/-- **Fast inner sum = naive inner sum.** -/
theorem inner_eq (c m r : Nat) (hc : 0 < c) : innerN c m r = innerF c m r := by
  have ⟨e1, e2⟩ := qr_spec hc m
  unfold innerF
  rw [e1, e2]
  have hs := spec c m
  cases h0 : Nat.beq (md c m) 0
  · -- c ∤ m
    apply innerN_none c m hc r
    intro z _ hz
    have := md_zero_of_dvd hc ⟨z * z, hz.symm⟩
    rw [this] at h0; exact Bool.noConfusion h0
  · have hm0 : md c m = 0 := LibMod.beq_true h0
    rw [hm0] at hs
    generalize dv c m = q at hs ⊢
    cases h1 : Nat.beq (isqrt q * isqrt q) q
    · apply innerN_none c m hc r
      intro z _ hz
      have hq : z * z = q := LibBurnside.nat_cancel hc _ _ (by rw [show z * z * c = c * (z * z) by lib_nat, hz, hs]; lib_nat)
      have hiz : isqrt q = z := isqrt_unique (by rw [hq]; exact Nat.le_refl _)
        (by rw [← hq]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by lib_nat_le))
      rw [hiz, hq, LibMod.beq_self] at h1; exact Bool.noConfusion h1
    · have hsq := LibMod.beq_true h1
      exact innerN_one c m (isqrt q) hc (by rw [hsq, hs]; lib_nat) r

example : innerN 3 48 10 = innerF 3 48 10 := by decide
example : innerN 2 50 6 = innerF 2 50 6 := by decide

end LibTern

#print axioms LibTern.innerN_one
#print axioms LibTern.inner_eq

#print axioms LibTern.sq_inj
#print axioms LibTern.innerN_none
