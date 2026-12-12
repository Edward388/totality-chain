/-
  lang/EvenNorm — T51 / G4 (b1) at all n, (sw4 s1) parity tool: **N z = z₁² + z₁z₂ + 3z₂² even ⇒ 4 | N z**
  (2 is inert in ℤ[θ]: N z is odd unless z₁, z₂ are both even), and the integer facts used for value 2n with n odd.
    even_four, odd_prod, cancel2
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.GaussInt
import lang.Euc11
import lib.IntRing

namespace EvenNorm

open Euc11 (en)

theorem odd_ne (o j : Int) (h1 : 2 * o + 1 = 2 * j) : False := GaussInt.int_odd_ne_even o j h1

/-- **N z even ⇒ 4 | N z.** -/
theorem even_four (z : Int × Int) (j : Int) (h : en z = 2 * j) : ∃ i, en z = 4 * i := by
  have e : en z = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2) := rfl
  rcases GaussInt.int_even_odd z.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases GaussInt.int_even_odd z.2 with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨a * a + a * b + 3 * (b * b), by rw [e, ha, hb]; lib_int⟩
  · exact (odd_ne (2 * (a * a) + a * (2 * b + 1) + 6 * (b * b) + 6 * b + 1) j
      (by rw [← h, e, ha, hb]; lib_int)).elim
  · exact (odd_ne (2 * (a * a) + 2 * a + 2 * a * b + b + 6 * (b * b)) j
      (by rw [← h, e, ha, hb]; lib_int)).elim
  · exact (odd_ne (2 * (a * a) + 3 * a + 2 * a * b + 7 * b + 6 * (b * b) + 2) j
      (by rw [← h, e, ha, hb]; lib_int)).elim

/-- **a b even with a and b odd is impossible.** -/
theorem odd_prod (a b j : Int) (ha : ∃ e, a = 2 * e + 1) (hb : ∃ e, b = 2 * e + 1) (h : a * b = 2 * j) : False := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨f, hf⟩ := hb
  exact odd_ne (2 * e * f + e + f) j (by rw [← h, he, hf]; lib_int)

/-- **2 a = 2 b ⇒ a = b.** -/
theorem cancel2 (a b : Int) (h : 2 * a = 2 * b) : a = b := by
  have z : 2 * (a - b) = 0 := by
    calc 2 * (a - b) = 2 * a - 2 * b := by lib_int
      _ = 2 * b - 2 * b := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ z with
  | inl t => exact absurd (Int.ofNat.inj t) (fun f => Nat.noConfusion f)
  | inr t =>
    have t' : a - b = 0 := t
    calc a = (a - b) + b := by lib_int
      _ = 0 + b := by rw [t']
      _ = b := by lib_int

end EvenNorm

#print axioms EvenNorm.odd_ne
#print axioms EvenNorm.even_four
#print axioms EvenNorm.odd_prod
#print axioms EvenNorm.cancel2
