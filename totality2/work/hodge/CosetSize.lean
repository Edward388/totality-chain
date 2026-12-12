/-
  hodge/CosetSize.lean — T41 cycle 1932 (goal G862c, step 3d): the solutions of CosetElim only occur for parts of
  size 1. A part c :: Q of a completed split of F_p ∪ {7p} with n₁ ordinary elements, δ special, η = [7p ∈ Q] has
  coset weight W = n₁ − δ(p − 1) and c ≡ −ΣQ ≡ −(n₁ + δ(1 + 6p) + 7pη) (mod 14). For p = 14a + v (v = 5, 3) and each
  solution (W, c mod 14) of CosetElim, either the part has n₁ + δ + η ≤ 1 elements besides c, or its complement does
  (p ≤ n₁ + δ + η). Lean 4 core plus hodge/CosetDev, lib/IntRing; no axioms.
-/
import hodge.CosetDev

namespace CosetSize
open ModHand

theorem le1 : ∀ x, x ≤ 1 → x = 0 ∨ x = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | n + 2, h => absurd h (fun h' => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos n)) h'))

theorem mod_ne (x r q : Nat) (hr : r < 14) (hr0 : r ≠ 0) (hx : x = r + q * 14) (h : x % 14 = 0) : False := by
  rw [hx, add_mul_mod' r 14 (Nat.succ_pos 13) q, mod_lt' r 14 hr] at h
  exact hr0 h

theorem size5 (a n1 δ η g : Nat) (W : Int) (hδ : δ ≤ 1) (hη : η ≤ 1) (hn : n1 + 1 ≤ 14 * a + 5)
    (hW : W = (n1 : Int) - (δ : Int) * (14 * (a : Int) + 4))
    (hg : (g + n1 + δ * (1 + 6 * (14 * a + 5)) + η * (7 * (14 * a + 5))) % 14 = 0)
    (hc : (W = -1 ∧ g = 1) ∨ W = 0 ∨ (W = 1 ∧ g = 13) ∨ (W = -(14 * (a : Int) + 4) ∧ g = 11)
      ∨ (W = 14 * (a : Int) + 4 ∧ g = 3)) :
    n1 + δ + η ≤ 1 ∨ 14 * a + 5 ≤ n1 + δ + η := by
  rcases le1 δ hδ with hd | hd <;> rcases le1 η hη with he | he <;> subst hd he
  all_goals (try rw [show ((0 : Nat) : Int) = 0 from rfl] at hW)
  all_goals (try rw [show ((1 : Nat) : Int) = 1 from rfl] at hW)
  all_goals rcases hc with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : (n1 : Int) = -1 := by rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]; lib_int
    exact Int.noConfusion e
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 0 + 0 ≤ 1; exact Nat.zero_le 1)
  · have e : (n1 : Int) = ((1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((1) : Nat) : Int)
      rw [show (((1) : Nat) : Int) = 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 1 + 0 + 0 ≤ 1; exact Nat.le_refl 1)
  · have e : ((n1 + 14 * a + 4 : Nat) : Int) = 0 := by
      show (n1 : Int) + 14 * (a : Int) + 4 = 0
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]; lib_int
    have e' := Int.ofNat.inj e
    rw [show n1 + 14 * a + 4 = (n1 + 14 * a + 3) + 1 by lib_nat] at e'
    exact Nat.noConfusion e'
  · have e : (n1 : Int) = ((14 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 4) : Nat) : Int)
      rw [show (((14 * a + 4) : Nat) : Int) = 14 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (0 + 1 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = -1 := by rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]; lib_int
    exact Int.noConfusion e
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 0 + 1 ≤ 1; exact Nat.le_refl 1)
  · have e : (n1 : Int) = ((1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((1) : Nat) : Int)
      rw [show (((1) : Nat) : Int) = 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (3 + 7 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : ((n1 + 14 * a + 4 : Nat) : Int) = 0 := by
      show (n1 : Int) + 14 * (a : Int) + 4 = 0
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]; lib_int
    have e' := Int.ofNat.inj e
    rw [show n1 + 14 * a + 4 = (n1 + 14 * a + 3) + 1 by lib_nat] at e'
    exact Nat.noConfusion e'
  · have e : (n1 : Int) = ((14 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 4) : Nat) : Int)
      rw [show (((14 * a + 4) : Nat) : Int) = 14 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 3 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 3) : Nat) : Int)
      rw [show (((14 * a + 3) : Nat) : Int) = 14 * (a : Int) + 3 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (2 + 7 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = ((14 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 4) : Nat) : Int)
      rw [show (((14 * a + 4) : Nat) : Int) = 14 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 5 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 5) : Nat) : Int)
      rw [show (((14 * a + 5) : Nat) : Int) = 14 * (a : Int) + 5 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 1 + 0 ≤ 1; exact Nat.le_refl 1)
  · have e : (n1 : Int) = ((28 * a + 8 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((28 * a + 8) : Nat) : Int)
      rw [show (((28 * a + 8) : Nat) : Int) = 28 * (a : Int) + 8 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.le.intro (k := 14 * a + 3) (by lib_nat) : 14 * a + 5 < 28 * a + 8 + 1) hn)
  · have e : (n1 : Int) = ((14 * a + 3 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 3) : Nat) : Int)
      rw [show (((14 * a + 3) : Nat) : Int) = 14 * (a : Int) + 3 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 4) : Nat) : Int)
      rw [show (((14 * a + 4) : Nat) : Int) = 14 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 1) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 5 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 5) : Nat) : Int)
      rw [show (((14 * a + 5) : Nat) : Int) = 14 * (a : Int) + 5 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (5 + 13 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = ((28 * a + 8 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 4) by rw [hW]; lib_int, h1]
      show _ = (((28 * a + 8) : Nat) : Int)
      rw [show (((28 * a + 8) : Nat) : Int) = 28 * (a : Int) + 8 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.le.intro (k := 14 * a + 3) (by lib_nat) : 14 * a + 5 < 28 * a + 8 + 1) hn)

theorem size3 (a n1 δ η g : Nat) (W : Int) (hδ : δ ≤ 1) (hη : η ≤ 1) (hn : n1 + 1 ≤ 14 * a + 3)
    (hW : W = (n1 : Int) - (δ : Int) * (14 * (a : Int) + 2))
    (hg : (g + n1 + δ * (1 + 6 * (14 * a + 3)) + η * (7 * (14 * a + 3))) % 14 = 0)
    (hc : (W = -1 ∧ g = 1) ∨ W = 0 ∨ (W = 1 ∧ g = 13) ∨ (W = -(14 * (a : Int) + 2) ∧ g = 9)
      ∨ (W = 14 * (a : Int) + 2 ∧ g = 5)) :
    n1 + δ + η ≤ 1 ∨ 14 * a + 3 ≤ n1 + δ + η := by
  rcases le1 δ hδ with hd | hd <;> rcases le1 η hη with he | he <;> subst hd he
  all_goals (try rw [show ((0 : Nat) : Int) = 0 from rfl] at hW)
  all_goals (try rw [show ((1 : Nat) : Int) = 1 from rfl] at hW)
  all_goals rcases hc with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : (n1 : Int) = -1 := by rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]; lib_int
    exact Int.noConfusion e
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 0 + 0 ≤ 1; exact Nat.zero_le 1)
  · have e : (n1 : Int) = ((1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((1) : Nat) : Int)
      rw [show (((1) : Nat) : Int) = 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 1 + 0 + 0 ≤ 1; exact Nat.le_refl 1)
  · have e : ((n1 + 14 * a + 2 : Nat) : Int) = 0 := by
      show (n1 : Int) + 14 * (a : Int) + 2 = 0
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]; lib_int
    have e' := Int.ofNat.inj e
    rw [show n1 + 14 * a + 2 = (n1 + 14 * a + 1) + 1 by lib_nat] at e'
    exact Nat.noConfusion e'
  · have e : (n1 : Int) = ((14 * a + 2 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 2) : Nat) : Int)
      rw [show (((14 * a + 2) : Nat) : Int) = 14 * (a : Int) + 2 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (0 + 1 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = -1 := by rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]; lib_int
    exact Int.noConfusion e
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 0 + 1 ≤ 1; exact Nat.le_refl 1)
  · have e : (n1 : Int) = ((1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((1) : Nat) : Int)
      rw [show (((1) : Nat) : Int) = 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (2 + 7 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : ((n1 + 14 * a + 2 : Nat) : Int) = 0 := by
      show (n1 : Int) + 14 * (a : Int) + 2 = 0
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]; lib_int
    have e' := Int.ofNat.inj e
    rw [show n1 + 14 * a + 2 = (n1 + 14 * a + 1) + 1 by lib_nat] at e'
    exact Nat.noConfusion e'
  · have e : (n1 : Int) = ((14 * a + 2 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 0 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 2) : Nat) : Int)
      rw [show (((14 * a + 2) : Nat) : Int) = 14 * (a : Int) + 2 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 1) : Nat) : Int)
      rw [show (((14 * a + 1) : Nat) : Int) = 14 * (a : Int) + 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (1 + 7 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = ((14 * a + 2 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 2) : Nat) : Int)
      rw [show (((14 * a + 2) : Nat) : Int) = 14 * (a : Int) + 2 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 3 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 3) : Nat) : Int)
      rw [show (((14 * a + 3) : Nat) : Int) = 14 * (a : Int) + 3 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inl (by show 0 + 1 + 0 ≤ 1; exact Nat.le_refl 1)
  · have e : (n1 : Int) = ((28 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((28 * a + 4) : Nat) : Int)
      rw [show (((28 * a + 4) : Nat) : Int) = 28 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.le.intro (k := 14 * a + 1) (by lib_nat) : 14 * a + 3 < 28 * a + 4 + 1) hn)
  · have e : (n1 : Int) = ((14 * a + 1 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 1) : Nat) : Int)
      rw [show (((14 * a + 1) : Nat) : Int) = 14 * (a : Int) + 1 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 0) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 2 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 2) : Nat) : Int)
      rw [show (((14 * a + 2) : Nat) : Int) = 14 * (a : Int) + 2 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exact Or.inr (Nat.le.intro (k := 1) (by lib_nat))
  · have e : (n1 : Int) = ((14 * a + 3 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((14 * a + 3) : Nat) : Int)
      rw [show (((14 * a + 3) : Nat) : Int) = 14 * (a : Int) + 3 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  · have e : (n1 : Int) = ((0 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((0) : Nat) : Int)
      rw [show (((0) : Nat) : Int) = 0 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    subst h2
    exact mod_ne _ 7 (3 + 13 * a) (Nat.le.intro (k := 6) rfl) (by intro h; exact Nat.noConfusion h) (by lib_nat) hg
  · have e : (n1 : Int) = ((28 * a + 4 : Nat) : Int) := by
      rw [show (n1 : Int) = W + 1 * (14 * (a : Int) + 2) by rw [hW]; lib_int, h1]
      show _ = (((28 * a + 4) : Nat) : Int)
      rw [show (((28 * a + 4) : Nat) : Int) = 28 * (a : Int) + 4 from rfl]; lib_int
    have hn1 := Int.ofNat.inj e
    subst hn1
    exfalso
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.le.intro (k := 14 * a + 1) (by lib_nat) : 14 * a + 3 < 28 * a + 4 + 1) hn)

end CosetSize

#print axioms CosetSize.le1
#print axioms CosetSize.mod_ne
#print axioms CosetSize.size5
#print axioms CosetSize.size3
