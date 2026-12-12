/-
  lang/HermTwoB — T51 / G4 (b1) at all n, (sw2b′) minimum-2 case, end: **the reduced form (2, r, W′) of
  lang/HermTwo has (r, W′) = (1, 1) or r ∈ {θ, 1 − θ}, W′ = 2** (2W′ − N r = 1 with N r ∈ {0, 1, 3, 3}; N r = 0 is
  excluded by parity).  With minimum 2 the first case is impossible (H(0, 1) = W′ = 1), leaving the class (2, θ, 2).
    two_ne_one     2 W ≠ 1
    two_mul_zero   2 x = 0 ⇒ x = 0
    two_cases      the statement
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.ModTwo11
import lang.Norm3
import lib.IntRing

namespace HermTwoB

open Euc11 (en)

theorem two_ne_one (W : Int) : 2 * W ≠ 1 := fun h => by
  cases W with
  | ofNat n =>
    match n, h with
    | 0, h =>
      have e : (2 : Int) * Int.ofNat 0 = Int.ofNat 0 := rfl
      rw [e] at h
      exact Nat.noConfusion (Int.ofNat.inj h)
    | n + 1, h =>
      have e : (2 : Int) * Int.ofNat (n + 1) = Int.ofNat ((2 * n + 1) + 1) := rfl
      rw [e] at h
      exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))
  | negSucc n =>
    have e : (2 : Int) * Int.negSucc n = Int.negSucc (2 * n + 1) := rfl
    rw [e] at h
    exact Int.noConfusion h

theorem two_mul_zero (x : Int) (h : 2 * x = 0) : x = 0 := Norm3.two_zero x h

theorem two_cases (W : Int) (r : Int × Int) (h : 2 * W - en r = 1)
    (hr : r = (0, 0) ∨ r = (1, 0) ∨ r = (0, 1) ∨ r = (1, -1)) :
    (r = (1, 0) ∧ W = 1) ∨ ((r = (0, 1) ∨ r = (1, -1)) ∧ W = 2) := by
  rcases hr with e | e | e | e
  · rw [e] at h
    exact absurd ((show 2 * W = 2 * W - en ((0 : Int), (0 : Int)) by
      show 2 * W = 2 * W - ((0 : Int) * 0 + 0 * 0 + 3 * (0 * 0)); lib_int).trans h) (two_ne_one W)
  · rw [e] at h
    refine Or.inl ⟨e, ?_⟩
    have z : 2 * (W - 1) = 0 := (show 2 * (W - 1) = (2 * W - en ((1 : Int), (0 : Int))) - 1 by
      show 2 * (W - 1) = (2 * W - ((1 : Int) * 1 + 1 * 0 + 3 * (0 * 0))) - 1; lib_int).trans
      (by rw [h]; rfl)
    exact (show W = (W - 1) + 1 by lib_int).trans (by rw [two_mul_zero _ z]; rfl)
  · rw [e] at h
    refine Or.inr ⟨Or.inl e, ?_⟩
    have z : 2 * (W - 2) = 0 := (show 2 * (W - 2) = (2 * W - en ((0 : Int), (1 : Int))) - 1 by
      show 2 * (W - 2) = (2 * W - ((0 : Int) * 0 + 0 * 1 + 3 * (1 * 1))) - 1; lib_int).trans
      (by rw [h]; rfl)
    exact (show W = (W - 2) + 2 by lib_int).trans (by rw [two_mul_zero _ z]; rfl)
  · rw [e] at h
    refine Or.inr ⟨Or.inr e, ?_⟩
    have z : 2 * (W - 2) = 0 := (show 2 * (W - 2) = (2 * W - en ((1 : Int), (-1 : Int))) - 1 by
      show 2 * (W - 2) = (2 * W - ((1 : Int) * 1 + 1 * (-1) + 3 * ((-1) * (-1)))) - 1; lib_int).trans
      (by rw [h]; rfl)
    exact (show W = (W - 2) + 2 by lib_int).trans (by rw [two_mul_zero _ z]; rfl)

end HermTwoB

#print axioms HermTwoB.two_ne_one
#print axioms HermTwoB.two_mul_zero
#print axioms HermTwoB.two_cases
