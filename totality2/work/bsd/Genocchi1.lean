/-
  bsd/Genocchi1.lean — T39 cycle 83: Genocchi family, piece (1): the classes d = ±p (and ±q by symmetry) on
  E : y² = x³ − (pq)²x, obstructed at 2.

  Lean 4 core plus bsd/Mod16 (Z16, r16, p4, odd16, r16_q4). For p, q ≡ 3 (mod 8):
    tbl_pos   v² + p q² w⁴ ≢ p z⁴  (mod 16) unless z, w are both even
    tbl_neg   v² + p z⁴ ≢ p q² w⁴   (mod 16) unless z, w are both even
    r16_38    p = 8j + 3 ⇒ p ≡ 3 or 11 (mod 16)
    desc_p    N² + pq²e⁴ = pM⁴  ⇒ M, e both even          (d = p)
    desc_mp   N² + pM⁴ = pq²e⁴  ⇒ M, e both even          (d = −p)
  (a primitive solution has M, e not both even, so these classes are empty).
-/
import bsd.Mod16

namespace Genocchi1
open Mod16

set_option maxHeartbeats 0 in
theorem tbl_pos (z w u s v : Z16) (hu : u = Z16.r3 ∨ u = Z16.r11) (hs : s = Z16.r3 ∨ s = Z16.r11)
    (hzw : odd16 z = true ∨ odd16 w = true) :
    (v.mul v).add ((u.mul (s.mul s)).mul (p4 w)) ≠ u.mul (p4 z) := by
  cases hu with
  | inl h => subst h; cases hs with
    | inl h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
  | inr h => subst h; cases hs with
    | inl h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))

set_option maxHeartbeats 0 in
theorem tbl_neg (z w u s v : Z16) (hu : u = Z16.r3 ∨ u = Z16.r11) (hs : s = Z16.r3 ∨ s = Z16.r11)
    (hzw : odd16 z = true ∨ odd16 w = true) :
    (v.mul v).add (u.mul (p4 z)) ≠ (u.mul (s.mul s)).mul (p4 w) := by
  cases hu with
  | inl h => subst h; cases hs with
    | inl h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
  | inr h => subst h; cases hs with
    | inl h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))
    | inr h2 => subst h2; cases hzw with
      | inl hz => cases z <;> first | exact Bool.noConfusion hz | (cases w <;> cases v <;> (intro e; exact Z16.noConfusion e))
      | inr hw => cases w <;> first | exact Bool.noConfusion hw | (cases z <;> cases v <;> (intro e; exact Z16.noConfusion e))

theorem r16_38 (j : Nat) :
    r16 ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) = Z16.r3 ∨
    r16 ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) = Z16.r11 := by
  repeat rw [r16_add]
  cases r16 j <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **d = p**: N² + pq²e⁴ = pM⁴ forces M, e both even. -/
theorem desc_p (P Q N M e : Nat) (hP : r16 P = Z16.r3 ∨ r16 P = Z16.r11) (hQ : r16 Q = Z16.r3 ∨ r16 Q = Z16.r11)
    (eq : N * N + P * (Q * Q) * q4 e = P * q4 M) :
    odd16 (r16 M) = false ∧ odd16 (r16 e) = false := by
  have k := congrArg r16 eq
  rw [r16_add, r16_mul, r16_mul, r16_mul, r16_mul, r16_mul, r16_q4, r16_q4] at k
  cases hM : odd16 (r16 M) with
  | true => exact absurd k (tbl_pos _ _ _ _ _ hP hQ (Or.inl hM))
  | false =>
    cases he : odd16 (r16 e) with
    | true => exact absurd k (tbl_pos _ _ _ _ _ hP hQ (Or.inr he))
    | false => exact ⟨rfl, rfl⟩

/-- **d = −p**: N² + pM⁴ = pq²e⁴ forces M, e both even. -/
theorem desc_mp (P Q N M e : Nat) (hP : r16 P = Z16.r3 ∨ r16 P = Z16.r11) (hQ : r16 Q = Z16.r3 ∨ r16 Q = Z16.r11)
    (eq : N * N + P * q4 M = P * (Q * Q) * q4 e) :
    odd16 (r16 M) = false ∧ odd16 (r16 e) = false := by
  have k := congrArg r16 eq
  rw [r16_add, r16_mul, r16_mul, r16_mul, r16_mul, r16_mul, r16_q4, r16_q4] at k
  cases hM : odd16 (r16 M) with
  | true => exact absurd k (tbl_neg _ _ _ _ _ hP hQ (Or.inl hM))
  | false =>
    cases he : odd16 (r16 e) with
    | true => exact absurd k (tbl_neg _ _ _ _ _ hP hQ (Or.inr he))
    | false => exact ⟨rfl, rfl⟩

end Genocchi1

#print axioms Genocchi1.tbl_pos
#print axioms Genocchi1.tbl_neg
#print axioms Genocchi1.r16_38
#print axioms Genocchi1.desc_p
#print axioms Genocchi1.desc_mp
