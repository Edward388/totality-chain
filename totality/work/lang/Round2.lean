/-
  lang/Round2 — T51 / G4 (b1) at all n, (sw2b′) the minimum-2 case: **reduction of b modulo 2O**, O = ℤ[θ],
  N(x + yθ) = x² + xy + 3y²: if N b is odd, then N(b − 2λ) ∈ {1, 3} for some λ ∈ O
  (b ≡ 1, θ or 1 + θ mod 2; the last is shifted to −1 + θ, of norm 3).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lib.IntRing

namespace Round2

theorem nat_parity : ∀ j : Nat, (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rcases nat_parity j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k, by rw [hk]⟩
    · exact Or.inl ⟨k + 1, by rw [hk]; lib_nat⟩

theorem parity (x : Int) : (∃ k, x = 2 * k) ∨ (∃ k, x = 2 * k + 1) := by
  cases x with
  | ofNat n =>
    rcases nat_parity n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨Int.ofNat k, by rw [hk]; rfl⟩
    · exact Or.inr ⟨Int.ofNat k, by rw [hk]; rfl⟩
  | negSucc n =>
    rcases nat_parity n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inr ⟨-(Int.ofNat k) - 1, ?_⟩
      calc Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
        _ = -(Int.ofNat (2 * k + 1)) := by rw [hk]
        _ = -(2 * Int.ofNat k + 1) := rfl
        _ = 2 * (-(Int.ofNat k) - 1) + 1 := by lib_int
    · refine Or.inl ⟨-(Int.ofNat k) - 1, ?_⟩
      calc Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
        _ = -(Int.ofNat (2 * k + 1 + 1)) := by rw [hk]
        _ = -(2 * Int.ofNat k + 1 + 1) := rfl
        _ = 2 * (-(Int.ofNat k) - 1) := by lib_int

theorem nat_two_ne_one : ∀ n : Nat, 2 * n ≠ 1
  | 0 => fun h => Nat.noConfusion h
  | n + 1 => fun h => by
    have h' : Nat.succ (Nat.succ (2 * n)) = Nat.succ 0 := h
    exact Nat.noConfusion (Nat.succ.inj h')

theorem two_ne_one (u : Int) : 2 * u ≠ 1 := by
  cases u with
  | ofNat n => exact fun h => nat_two_ne_one n (Int.ofNat.inj h)
  | negSucc n =>
    intro h
    have h' : Int.negSucc (2 * n + 1) = Int.ofNat 1 := h
    exact Int.noConfusion h'

/-- **N b odd ⇒ N(b − 2λ) ∈ {1, 3} for some λ.** -/
theorem round2 (b1 b2 t : Int) (h : b1 * b1 + b1 * b2 + 3 * (b2 * b2) = 2 * t + 1) :
    ∃ l1 l2 : Int, (b1 - 2 * l1) * (b1 - 2 * l1) + (b1 - 2 * l1) * (b2 - 2 * l2) + 3 * ((b2 - 2 * l2) * (b2 - 2 * l2)) = 1 ∨
      (b1 - 2 * l1) * (b1 - 2 * l1) + (b1 - 2 * l1) * (b2 - 2 * l2) + 3 * ((b2 - 2 * l2) * (b2 - 2 * l2)) = 3 := by
  rcases parity b1 with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases parity b2 with ⟨q, hq⟩ | ⟨q, hq⟩
  · exfalso
    rw [hp, hq] at h
    apply two_ne_one (2 * (p * p + p * q + 3 * (q * q)) - t)
    calc 2 * (2 * (p * p + p * q + 3 * (q * q)) - t)
        = (2 * p * (2 * p) + 2 * p * (2 * q) + 3 * (2 * q * (2 * q))) - 2 * t := by lib_int
      _ = (2 * t + 1) - 2 * t := by rw [h]
      _ = 1 := by lib_int
  · refine ⟨p, q, Or.inr ?_⟩
    rw [hp, hq]; lib_int
  · refine ⟨p, q, Or.inl ?_⟩
    rw [hp, hq]; lib_int
  · refine ⟨p + 1, q, Or.inr ?_⟩
    rw [hp, hq]; lib_int

end Round2

#print axioms Round2.nat_parity
#print axioms Round2.parity
#print axioms Round2.nat_two_ne_one
#print axioms Round2.two_ne_one
#print axioms Round2.round2
