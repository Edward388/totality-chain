/-
  lib/DescSqfree.lean — T46 shared library (G2323, for agent1 and agent2): lib/DescPrime for d with a prime q
  exactly dividing it.  If d = q·d′ with q prime and q ∤ d′, then for integers r, s
      d·s² = r²  ⇒  s = 0 ∧ r = 0
  (q ∣ r² ⇒ r = q r′ ⇒ d′s² = q r′² ⇒ q ∣ s (q ∤ d′) ⇒ s = q s′ ⇒ d s′² = r′², |s′| < |s|).
    desc_fuel_d, desc_sqfree
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DescPrime

namespace LibDescSqfree
open LibInt LibGcd LibNormPiA LibDescPrime

theorem desc_fuel_d {q : Nat} (hP : ∀ d, d ∣ q → d = 1 ∨ d = q) (hq : 2 ≤ q) {d' : Int}
    (hd' : ¬ IDv (q : Int) d') :
    ∀ n : Nat, ∀ r s : Int, s.natAbs ≤ n → (q : Int) * d' * (s * s) = r * r → s = 0
  | 0, r, s, hs, _ => by
    cases s with
    | ofNat k => cases k with
      | zero => rfl
      | succ k => exact absurd hs (by intro h; exact Nat.noConfusion (Nat.le_zero.mp h))
    | negSucc k => exact absurd hs (by intro h; exact Nat.noConfusion (Nat.le_zero.mp h))
  | n + 1, r, s, hs, h => by
    have hq0 : (q : Int) ≠ 0 := natCast_ne (Nat.lt_of_lt_of_le (by decide) hq)
    have hr : IDv (q : Int) r := dvd_of_sq hP ⟨d' * (s * s), by rw [← h]; lib_int⟩
    obtain ⟨r', hr'⟩ := hr
    have e1 : (q : Int) * (d' * (s * s)) = (q : Int) * ((q : Int) * (r' * r')) := by
      have : (q : Int) * (d' * (s * s)) = (q : Int) * d' * (s * s) := by lib_int
      rw [this, h, hr']; lib_int
    have e2 : d' * (s * s) = (q : Int) * (r' * r') := cancel_int hq0 e1
    have hs' : IDv (q : Int) s := by
      cases euclid_int hP ⟨r' * r', e2⟩ with
      | inl h1 => exact absurd h1 hd'
      | inr h2 => exact dvd_of_sq hP h2
    obtain ⟨s', hs''⟩ := hs'
    have e3 : (q : Int) * ((q : Int) * d' * (s' * s')) = (q : Int) * (r' * r') := by
      rw [← e2, hs'']; lib_int
    have e4 : (q : Int) * d' * (s' * s') = r' * r' := cancel_int hq0 e3
    have habs : s.natAbs = q * s'.natAbs := by rw [hs'', natAbs_mul]; rfl
    cases hk : s'.natAbs with
    | zero =>
      have : s' = 0 := by
        cases s' with
        | ofNat k => cases k with
          | zero => rfl
          | succ k => exact Nat.noConfusion hk
        | negSucc k => exact Nat.noConfusion hk
      rw [hs'', this]; rfl
    | succ m =>
      have hle : m + 1 ≤ n := step_le hq (by rw [← hk, ← habs]; exact hs)
      have z := desc_fuel_d hP hq hd' n r' s' (by rw [hk]; exact hle) e4
      rw [hs'', z]; rfl

/-- **d s² = r² ⇒ s = r = 0** when a prime q divides d exactly once. -/
theorem desc_sqfree {q : Nat} (hP : ∀ d, d ∣ q → d = 1 ∨ d = q) (hq : 2 ≤ q) {d' r s : Int}
    (hd' : ¬ IDv (q : Int) d') (h : (q : Int) * d' * (s * s) = r * r) : s = 0 ∧ r = 0 := by
  have hs := desc_fuel_d hP hq hd' s.natAbs r s (Nat.le_refl _) h
  refine ⟨hs, sq_zero ?_⟩
  rw [← h, hs]; lib_int

end LibDescSqfree

#print axioms LibDescSqfree.desc_fuel_d
#print axioms LibDescSqfree.desc_sqfree
