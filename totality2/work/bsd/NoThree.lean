/-
  bsd/NoThree.lean — T39 cycle 280 (goal G23, step 1): E_n(Q) has no point of order 3, every n ≥ 1, axiom-free.

  Lean 4 core plus bsd/NoFour (sq_nat), lib/IntRing (lib_int, int_noZD), lib/Semi (lib_nat). For P = (X/b², c/b³)
  on E_n (b, c > 0): 3P = O iff 2P = −P iff x(2P) = x(P), i.e. U²b² = X·V² (U = X² + n²b⁴, V = 2cb). On the curve
      U²b² − XV² = −b²·ψ,   ψ = 3X⁴ − 6n²X²b⁴ − n⁴b⁸,     3ψ = (3X² − 3n²b⁴)² − 3(2n²b⁴)²
  so x(2P) = x(P) gives (3X² − 3n²b⁴)² = 3(2n²b⁴)², and √3 ∉ Q:
    three_sq    3 ∣ a² ⇒ 3 ∣ a;   no_sqrt3   a² ≠ 3c² (c > 0)
    no_three    U²b² ≠ X V²
-/
import bsd.NoFour

namespace NoThree
open LibInt TorsionImage NoFour

theorem mod3 : ∀ a : Nat, ∃ k, a = 3 * k ∨ a = 3 * k + 1 ∨ a = 3 * k + 2
  | 0 => ⟨0, Or.inl rfl⟩
  | a + 1 => by
    have ⟨k, h⟩ := mod3 a
    cases h with
    | inl h => exact ⟨k, Or.inr (Or.inl (by rw [h]))⟩
    | inr h => cases h with
      | inl h => exact ⟨k, Or.inr (Or.inr (by rw [h]))⟩
      | inr h => exact ⟨k + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem three_ne1 : ∀ x y : Nat, 3 * x + 1 ≠ 3 * y
  | x, 0, h => Nat.noConfusion h
  | 0, y + 1, h => by
    have : 1 = 3 * y + 3 := by rw [← show 3 * (y + 1) = 3 * y + 3 by lib_nat]; exact h
    exact Nat.noConfusion (Nat.succ.inj this).symm
  | x + 1, y + 1, h => three_ne1 x y (by
      have : 3 * x + 1 + 3 = 3 * y + 3 := by
        rw [show 3 * x + 1 + 3 = 3 * (x + 1) + 1 by lib_nat, show 3 * y + 3 = 3 * (y + 1) by lib_nat]; exact h
      exact nadd_right_cancel 3 this)

theorem third_cancel : ∀ x y : Nat, 3 * x = 3 * y → x = y
  | 0, 0, _ => rfl
  | 0, y + 1, h => by
    have : 0 = 3 * y + 3 := by rw [show 3 * y + 3 = 3 * (y + 1) by lib_nat]; exact h
    exact Nat.noConfusion this
  | x + 1, 0, h => by
    have : 3 * x + 3 = 0 := by rw [show 3 * x + 3 = 3 * (x + 1) by lib_nat]; exact h
    exact Nat.noConfusion this
  | x + 1, y + 1, h => by
    have : 3 * x + 3 = 3 * y + 3 := by
      rw [show 3 * x + 3 = 3 * (x + 1) by lib_nat, show 3 * y + 3 = 3 * (y + 1) by lib_nat]; exact h
    rw [third_cancel x y (nadd_right_cancel 3 this)]

theorem three_sq (a X : Nat) (h : a * a = 3 * X) : ∃ c, a = 3 * c := by
  have ⟨k, hk⟩ := mod3 a
  cases hk with
  | inl e => exact ⟨k, e⟩
  | inr e => cases e with
    | inl e =>
      rw [e, show (3 * k + 1) * (3 * k + 1) = 3 * (3 * k * k + 2 * k) + 1 by lib_nat] at h
      exact absurd h (three_ne1 _ _)
    | inr e =>
      rw [e, show (3 * k + 2) * (3 * k + 2) = 3 * (3 * k * k + 4 * k + 1) + 1 by lib_nat] at h
      exact absurd h (three_ne1 _ _)

/-- **√3 is irrational.** -/
theorem no_sqrt3 : ∀ F b, b ≤ F → 0 < b → ∀ a, a * a ≠ 3 * (b * b)
  | 0, b, hb, hpos, _, _ => absurd (Nat.lt_of_lt_of_le hpos hb) (Nat.lt_irrefl 0)
  | F + 1, b, hb, hpos, a, h => by
    have ⟨c, hc⟩ := three_sq a (b * b) h
    rw [hc, show 3 * c * (3 * c) = 3 * (3 * (c * c)) by lib_nat] at h
    have h1 := third_cancel _ _ h
    have ⟨d, hd⟩ := three_sq b (c * c) h1.symm
    rw [hd, show 3 * d * (3 * d) = 3 * (3 * (d * d)) by lib_nat] at h1
    have h2 := third_cancel _ _ h1
    have dpos : 0 < d := by
      cases d with
      | zero => rw [hd] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      | succ d => exact Nat.succ_pos d
    have dlt : d < b := by
      rw [hd, show 3 * d = d + 2 * d by lib_nat]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 1) dpos)
    exact no_sqrt3 F d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le dlt hb)) dpos c h2

/-- **No rational point of order 3 on E_n**: x(2P) ≠ x(P). -/
theorem no_three (X : Int) (n b c : Nat) (hn : 0 < n) (hb : 0 < b)
    (hcurve : (c : Int) * c = X * X * X - n * n * X * ((b : Int) * b * b * b)) :
    (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * ((b : Int) * b)
      ≠ X * ((2 * (c : Int) * b) * (2 * (c : Int) * b)) := by
  intro h
  -- −b²ψ = 0
  have e1 : ((b : Int) * b) * (3 * (X * X * X * X) - 6 * n * n * (X * X) * ((b : Int) * b * b * b)
      - n * n * n * n * ((b : Int) * b * b * b * ((b : Int) * b * b * b))) = 0 := by
    have : X * ((2 * (c : Int) * b) * (2 * (c : Int) * b)) = 4 * ((b : Int) * b) * X * ((c : Int) * c) := by lib_int
    rw [this, hcurve] at h
    have id1 : ((b : Int) * b) * (3 * (X * X * X * X) - 6 * n * n * (X * X) * ((b : Int) * b * b * b)
        - n * n * n * n * ((b : Int) * b * b * b * ((b : Int) * b * b * b)))
        = 4 * ((b : Int) * b) * X * (X * X * X - n * n * X * ((b : Int) * b * b * b))
          - (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * (X * X + (n : Int) * n * ((b : Int) * b * b * b)) * ((b : Int) * b) := by
      lib_int
    rw [id1, ← h]; lib_int
  have hb2 : ((b : Int) * b) ≠ 0 := by
    intro z
    cases int_noZD _ _ z with
    | inl z => exact Nat.lt_irrefl 0 (Int.ofNat.inj z ▸ hb)
    | inr z => exact Nat.lt_irrefl 0 (Int.ofNat.inj z ▸ hb)
  have hψ : 3 * (X * X * X * X) - 6 * n * n * (X * X) * ((b : Int) * b * b * b)
      - n * n * n * n * ((b : Int) * b * b * b * ((b : Int) * b * b * b)) = 0 := by
    cases int_noZD _ _ e1 with
    | inl z => exact absurd z hb2
    | inr z => exact z
  -- (3X² − 3n²b⁴)² = 3(2n²b⁴)²
  have e2 : (3 * (X * X) - 3 * n * n * ((b : Int) * b * b * b)) * (3 * (X * X) - 3 * n * n * ((b : Int) * b * b * b))
      = 3 * ((2 * n * n * ((b : Int) * b * b * b)) * (2 * n * n * ((b : Int) * b * b * b))) := by
    have : (3 * (X * X) - 3 * n * n * ((b : Int) * b * b * b)) * (3 * (X * X) - 3 * n * n * ((b : Int) * b * b * b))
        = 3 * ((2 * n * n * ((b : Int) * b * b * b)) * (2 * n * n * ((b : Int) * b * b * b)))
          + 3 * (3 * (X * X * X * X) - 6 * n * n * (X * X) * ((b : Int) * b * b * b)
            - n * n * n * n * ((b : Int) * b * b * b * ((b : Int) * b * b * b))) := by lib_int
    rw [this, hψ]; lib_int
  have ⟨k, hk⟩ := sq_nat (3 * (X * X) - 3 * n * n * ((b : Int) * b * b * b))
  rw [hk] at e2
  have e3 : Int.ofNat (k * k) = Int.ofNat (3 * ((2 * n * n * (b * b * b * b)) * (2 * n * n * (b * b * b * b)))) := by
    rw [e2]; rfl
  have hv : 0 < 2 * n * n * (b * b * b * b) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hn) hn) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hb) hb) hb)
  exact no_sqrt3 _ _ (Nat.le_refl _) hv k (Int.ofNat.inj e3)

end NoThree

#print axioms NoThree.three_sq
#print axioms NoThree.no_sqrt3
#print axioms NoThree.no_three
