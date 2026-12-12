/-
  bsd/TorsionImage.lean — T39 cycle 245 (goal G7): the 2-torsion of E_n : y² = x³ − n²x maps injectively under the
  2-descent map, for every n ≥ 1.

  Lean 4 core plus lib/Semi (lib_nat). With e = (0, n, −n), the descent map in the coordinates (x − e₁, x − e₂)
  sends T₀ = (0, 0) ↦ (−1, −n), T₁ = (n, 0) ↦ (n, 2), T₂ = (−n, 0) ↦ (−n, −2n) modulo squares (TorsionShift,
  DescentHomFull). Each image is non-trivial because one coordinate is not a rational square:
    neg_not_sq     a² + n·b² = 0, n, b > 0 is impossible        (−1, −n: negative)
    no_sqrt2       a² = 2b², b > 0 is impossible                 (2: by descent, hand parity)
  so the image of E_n[2] ≅ (Z/2)² has order 4 — the "+2" in dim Sel₂ = r + 2 used with Monsky's matrix
  (MonskyCheck: s₂ = dim Sel₂ − 2).
-/
import lib.Semi

namespace TorsionImage

theorem parity : ∀ n : Nat, ∃ k, n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    have ⟨k, hk⟩ := parity n
    cases hk with
    | inl h => exact ⟨k, Or.inr (by rw [h])⟩
    | inr h => exact ⟨k + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem odd_ne_even : ∀ x y : Nat, 2 * x + 1 ≠ 2 * y
  | 0, 0, h => Nat.noConfusion h
  | 0, y + 1, h => by
    have h' : 0 + 1 = (2 * y + 1) + 1 := by rw [show (2 * y + 1) + 1 = 2 * (y + 1) by lib_nat]; exact h
    exact Nat.noConfusion (Nat.succ.inj h')
  | x + 1, 0, h => Nat.noConfusion h
  | x + 1, y + 1, h => by
    have h' : (2 * x + 1) + 1 + 1 = (2 * y) + 1 + 1 := by
      rw [show (2 * x + 1) + 1 + 1 = 2 * (x + 1) + 1 by lib_nat, show 2 * y + 1 + 1 = 2 * (y + 1) by lib_nat]; exact h
    exact odd_ne_even x y (Nat.succ.inj (Nat.succ.inj h'))

theorem half_cancel : ∀ x y : Nat, 2 * x = 2 * y → x = y
  | 0, 0, _ => rfl
  | 0, y + 1, h => by
    have h' : 0 = 2 * y + 1 + 1 := by rw [show 2 * y + 1 + 1 = 2 * (y + 1) by lib_nat]; exact h
    exact Nat.noConfusion h'
  | x + 1, 0, h => by
    have h' : 2 * x + 1 + 1 = 0 := by rw [show 2 * x + 1 + 1 = 2 * (x + 1) by lib_nat]; exact h
    exact Nat.noConfusion h'
  | x + 1, y + 1, h => by
    have h' : 2 * x + 1 + 1 = 2 * y + 1 + 1 := by
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by lib_nat, show 2 * y + 1 + 1 = 2 * (y + 1) by lib_nat]; exact h
    rw [half_cancel x y (Nat.succ.inj (Nat.succ.inj h'))]

theorem sq_even (a X : Nat) (h : a * a = 2 * X) : ∃ c, a = 2 * c := by
  have ⟨k, hk⟩ := parity a
  cases hk with
  | inl e => exact ⟨k, e⟩
  | inr e =>
    rw [e, show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by lib_nat] at h
    exact absurd h (odd_ne_even _ _)

/-- **√2 is irrational.** -/
theorem no_sqrt2 : ∀ F b, b ≤ F → 0 < b → ∀ a, a * a ≠ 2 * (b * b)
  | 0, b, hb, hpos, _, _ => absurd (Nat.lt_of_lt_of_le hpos hb) (Nat.lt_irrefl 0)
  | F + 1, b, hb, hpos, a, h => by
    have ⟨c, hc⟩ := sq_even a (b * b) h
    rw [hc, show 2 * c * (2 * c) = 2 * (2 * (c * c)) by lib_nat] at h
    have h1 := half_cancel _ _ h
    have ⟨d, hd⟩ := sq_even b (c * c) h1.symm
    rw [hd, show 2 * d * (2 * d) = 2 * (2 * (d * d)) by lib_nat] at h1
    have h2 := half_cancel _ _ h1
    -- c² = 2d², and 0 < d < b
    have dpos : 0 < d := by
      cases d with
      | zero => rw [hd] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      | succ d => exact Nat.succ_pos d
    have dlt : d < b := by
      rw [hd, Nat.two_mul]; exact Nat.lt_add_of_pos_right dpos
    exact no_sqrt2 F d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le dlt hb)) dpos c h2

theorem neg_not_sq (a n b : Nat) (hn : 0 < n) (hb : 0 < b) : a * a + n * (b * b) ≠ 0 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ b =>
      rw [show a * a + (n + 1) * ((b + 1) * (b + 1)) = (a * a + n * ((b + 1) * (b + 1)) + b * b + 2 * b) + 1 by lib_nat]
      exact fun h => Nat.noConfusion h

/-- **The three non-trivial torsion images are non-trivial**, for every n ≥ 1: −1 (T₀), 2 (T₁) and −n (T₂) are not
    rational squares (a rational square q = a/b, b > 0, means a² = q·b²). -/
theorem torsion_image (n : Nat) (hn : 0 < n) :
    (∀ a b, 0 < b → a * a + 1 * (b * b) ≠ 0) ∧ (∀ a b, 0 < b → a * a ≠ 2 * (b * b)) ∧
      (∀ a b, 0 < b → a * a + n * (b * b) ≠ 0) :=
  ⟨fun a b hb => neg_not_sq a 1 b (Nat.lt_succ_self 0) hb,
   fun a b hb => no_sqrt2 b b (Nat.le_refl b) hb a,
   fun a b hb => neg_not_sq a n b hn hb⟩

end TorsionImage

#print axioms TorsionImage.parity
#print axioms TorsionImage.odd_ne_even
#print axioms TorsionImage.half_cancel
#print axioms TorsionImage.sq_even
#print axioms TorsionImage.no_sqrt2
#print axioms TorsionImage.neg_not_sq
#print axioms TorsionImage.torsion_image
