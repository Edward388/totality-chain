/-
  lib/SU2LevelLow.lean — T46 shared library: parity and simple current for the powers of the handle matrix
  (lib/SU2LevelHandle), and the genus g counts at levels 1 and 2 for every g.
    Hd_odd, Hp_odd   i, n ≤ k, i + n odd  ->  Hd k i n = 0,  Hp k g i n = 0
    Hp_cur           i + i' = k, n + n' = k  ->  Hp k g i n = Hp k g i' n'
    Zg_one           Zg 1 g = 2^g
    two_step         at level 2, x_g = Hp 2 g 0 0 and y_g = Hp 2 g 2 0 satisfy x' = 3x + y, y' = x + 3y
    two_sum, two_diff    x_g + y_g = 4^g,  x_g = y_g + 2^g
    Zg_two           Zg 2 g + Zg 2 g = 4^g + 2^g
    low_check        spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelHandle

namespace LibSU2LevelLow
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur
  LibSU2LevelRow LibSU2LevelHandle LibSU2LevelSym

theorem parity : ∀ m : Nat, (∃ p, m = p + p) ∨ (∃ p, m = p + p + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 => match parity m with
    | Or.inl ⟨p, h⟩ => Or.inr ⟨p, congrArg (· + 1) h⟩
    | Or.inr ⟨p, h⟩ => Or.inl ⟨p + 1, by rw [h]; lib_nat⟩

theorem even_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, _ => fun h => Nat.noConfusion h
  | a + 1, 0 => fun h => by
    rw [show a + 1 + (a + 1) = (a + a + 1) + 1 by lib_nat] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | a + 1, b + 1 => fun h => by
    rw [show a + 1 + (a + 1) = (a + a) + 1 + 1 by lib_nat, show b + 1 + (b + 1) + 1 = (b + b + 1) + 1 + 1 by lib_nat] at h
    exact even_ne_odd a b (Nat.succ.inj (Nat.succ.inj h))

/-- **The handle matrix connects only labels of equal parity.** -/
theorem Hd_odd (k i n r : Nat) (hi : i ≤ k) (hn : n ≤ k) (h : i + n = r + r + 1) : Hd k i n = 0 := by
  rw [Hd_mu k i n hi hn]
  refine sN_zero _ _ (fun a _ => ?_)
  match parity a with
  | Or.inr ⟨p, e⟩ => rw [e, tr_odd, Nat.zero_mul]
  | Or.inl ⟨p, e⟩ =>
    rw [fus_of_zero k i a n (cg_odd i a n (r + p) (by
      rw [e, show i + (p + p) + n = i + n + (p + p) by lib_nat, h]; lib_nat)), Nat.mul_zero]

theorem Hp_odd (k n : Nat) (hn : n ≤ k) : ∀ g i r, i ≤ k → i + n = r + r + 1 → Hp k g i n = 0
  | 0, i, r, _, h => dl_ne i n (ne_odd i n r h)
  | g + 1, i, r, hi, h => by
    refine sN_zero _ _ (fun m hm => ?_)
    have hm' : m ≤ k := Nat.le_of_lt_succ hm
    match parity (i + m) with
    | Or.inr ⟨p, e⟩ => rw [Hd_odd k i m p hi hm' e, Nat.zero_mul]
    | Or.inl ⟨p, e⟩ =>
      match parity (m + n) with
      | Or.inr ⟨s, e2⟩ => rw [Hp_odd k n hn g m s hm' e2, Nat.mul_zero]
      | Or.inl ⟨s, e2⟩ =>
        have a : (p + s) + (p + s) = (r + m) + (r + m) + 1 := by
          rw [show p + s + (p + s) = p + p + (s + s) by lib_nat, ← e, ← e2,
            show i + m + (m + n) = i + n + (m + m) by lib_nat, h]
          lib_nat
        exact absurd a (even_ne_odd _ _)

/-- **Simple current on the powers of the handle matrix.** -/
theorem Hp_cur (k g i i' n n' : Nat) (hi : i + i' = k) (hn : n + n' = k) : Hp k g i n = Hp k g i' n' := by
  rw [Hp_mu k g i n (le_of_sum hi) (le_of_sum hn), Hp_mu k g i' n' (le_of_sum' hi) (le_of_sum' hn)]
  exact sN_congr_lt _ _ _ (fun a ha => by rw [fus_current k i i' a n n' hi (Nat.le_of_lt_succ ha) hn])

/-- **Level 1: 2^g.** -/
theorem Zg_one : ∀ g, Zg 1 g = 2 ^ g
  | 0 => rfl
  | g + 1 => by
    show 0 + Hd 1 0 0 * Hp 1 g 0 0 + Hd 1 0 1 * Hp 1 g 1 0 = 2 ^ g * 2
    have e : Hp 1 g 0 0 = 2 ^ g := Zg_one g
    rw [show Hd 1 0 0 = 2 by decide, show Hd 1 0 1 = 0 by decide, e, Nat.zero_mul, Nat.zero_add, Nat.mul_comm]; rfl

/-- **The recursion at level 2.** -/
theorem two_step (g : Nat) : Hp 2 (g + 1) 0 0 = 3 * Hp 2 g 0 0 + Hp 2 g 2 0 ∧ Hp 2 (g + 1) 2 0 = Hp 2 g 0 0 + 3 * Hp 2 g 2 0 := by
  refine ⟨?_, ?_⟩
  · show 0 + Hd 2 0 0 * Hp 2 g 0 0 + Hd 2 0 1 * Hp 2 g 1 0 + Hd 2 0 2 * Hp 2 g 2 0 = _
    rw [show Hd 2 0 0 = 3 by decide, show Hd 2 0 1 = 0 by decide, show Hd 2 0 2 = 1 by decide]
    generalize Hp 2 g 0 0 = x; generalize Hp 2 g 1 0 = y; generalize Hp 2 g 2 0 = z; lib_nat
  · show 0 + Hd 2 2 0 * Hp 2 g 0 0 + Hd 2 2 1 * Hp 2 g 1 0 + Hd 2 2 2 * Hp 2 g 2 0 = _
    rw [show Hd 2 2 0 = 1 by decide, show Hd 2 2 1 = 0 by decide, show Hd 2 2 2 = 3 by decide]
    generalize Hp 2 g 0 0 = x; generalize Hp 2 g 1 0 = y; generalize Hp 2 g 2 0 = z; lib_nat

theorem two_sum : ∀ g, Hp 2 g 0 0 + Hp 2 g 2 0 = 4 ^ g
  | 0 => rfl
  | g + 1 => by
    rw [(two_step g).1, (two_step g).2]
    show _ = 4 ^ g * 4
    rw [← two_sum g]; generalize Hp 2 g 0 0 = x; generalize Hp 2 g 2 0 = z; lib_nat

theorem two_diff : ∀ g, Hp 2 g 0 0 = Hp 2 g 2 0 + 2 ^ g
  | 0 => rfl
  | g + 1 => by
    rw [(two_step g).1, (two_step g).2]
    show _ = _ + 2 ^ g * 2
    rw [two_diff g]; generalize Hp 2 g 2 0 = z; generalize 2 ^ g = p; lib_nat

/-- **Level 2: twice the count is 4^g + 2^g.** -/
theorem Zg_two (g : Nat) : Zg 2 g + Zg 2 g = 4 ^ g + 2 ^ g := by
  show Hp 2 g 0 0 + Hp 2 g 0 0 = _
  rw [← two_sum g]
  have e := congrArg (Hp 2 g 0 0 + ·) (two_diff g)
  exact e.trans (by generalize Hp 2 g 0 0 = x; generalize Hp 2 g 2 0 = z; generalize 2 ^ g = p; lib_nat)

/-- **Spot checks: 1, 3, 10, 36 at level 2 (the numbers of even theta characteristics for g = 0, 1, 2, 3).** -/
theorem low_check : Zg 2 0 = 1 ∧ Zg 2 1 = 3 ∧ Zg 2 2 = 10 ∧ Zg 2 3 = 36 := by decide

end LibSU2LevelLow

#print axioms LibSU2LevelLow.parity
#print axioms LibSU2LevelLow.even_ne_odd
#print axioms LibSU2LevelLow.Hd_odd
#print axioms LibSU2LevelLow.Hp_odd
#print axioms LibSU2LevelLow.Hp_cur
#print axioms LibSU2LevelLow.Zg_one
#print axioms LibSU2LevelLow.two_step
#print axioms LibSU2LevelLow.two_sum
#print axioms LibSU2LevelLow.two_diff
#print axioms LibSU2LevelLow.Zg_two
#print axioms LibSU2LevelLow.low_check
