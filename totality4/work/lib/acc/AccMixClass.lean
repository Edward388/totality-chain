/-
  lib/acc/AccMixClass.lean — T46 shared library, P vs NP cell 5' (round 888, route h1 of W65win). **A mixed-weight
  gate sum is a weighted sum of four class counts.** cw a y w n = number of positions e < n with y e = true and
  a e = w. If every weight below n is in {0, 1, 2, 4, 5}, then sw a y n = cw 1 + 2 cw 2 + 4 cw 4 + 5 cw 5 (sw_class),
  so a MOD_6 gate on mixed weights is a function of the four counts, symmetric inside each weight class (the
  four-variable form of the 0/1 window argument). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Win
namespace LibAccMixClass
set_option autoImplicit false
open LibAccMod2Affine (sw)

/-- Number of positions e < n with y e = true and weight a e = w. -/
def cw (a : Nat → Nat) (y : Nat → Bool) (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cw a y w n + cond (y n && Nat.beq (a n) w) 1 0

theorem cw_hit (a : Nat → Nat) (y : Nat → Bool) (w n : Nat) (hy : y n = true) (ha : a n = w) :
    cw a y w (n + 1) = cw a y w n + 1 := by
  show cw a y w n + cond (y n && Nat.beq (a n) w) 1 0 = _
  rw [hy, ha, LibMod.beq_self w]; rfl

theorem cw_miss (a : Nat → Nat) (y : Nat → Bool) (w n : Nat) (h : (y n && Nat.beq (a n) w) = false) :
    cw a y w (n + 1) = cw a y w n := by
  show cw a y w n + cond (y n && Nat.beq (a n) w) 1 0 = _
  rw [h]; rfl

/-- The class form. -/
def cf (a : Nat → Nat) (y : Nat → Bool) (n : Nat) : Nat :=
  cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n

theorem bne (u v : Nat) (h : u ≠ v) : Nat.beq u v = false :=
  match hb : Nat.beq u v with
  | true => absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

/-- **sw_class.** -/
theorem sw_class (a : Nat → Nat) (y : Nat → Bool) :
    ∀ n, (∀ e, e < n → a e = 0 ∨ a e = 1 ∨ a e = 2 ∨ a e = 4 ∨ a e = 5) → sw a y n = cf a y n
  | 0, _ => rfl
  | n + 1, hw => by
    have ih := sw_class a y n (fun e he => hw e (Nat.lt_succ_of_lt he))
    show sw a y n + cond (y n) (a n) 0 = cf a y (n + 1)
    rw [ih]
    unfold cf
    cases hy : y n with
    | false =>
      rw [cw_miss a y 1 n (by rw [hy]; try rfl), cw_miss a y 2 n (by rw [hy]; try rfl), cw_miss a y 4 n (by rw [hy]; try rfl),
        cw_miss a y 5 n (by rw [hy]; try rfl)]
      rfl
    | true =>
      rcases hw n (Nat.lt_succ_self n) with h | h | h | h | h
      · rw [cw_miss a y 1 n (by rw [hy, h]; try rfl), cw_miss a y 2 n (by rw [hy, h]; try rfl),
          cw_miss a y 4 n (by rw [hy, h]; try rfl), cw_miss a y 5 n (by rw [hy, h]; try rfl), h]
        rfl
      · rw [cw_hit a y 1 n hy h, cw_miss a y 2 n (by rw [hy, h]; try rfl),
          cw_miss a y 4 n (by rw [hy, h]; try rfl), cw_miss a y 5 n (by rw [hy, h]; try rfl), h]
        show cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n + 1 = cw a y 1 n + 1 + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n
        lib_nat
      · rw [cw_miss a y 1 n (by rw [hy, h]; try rfl), cw_hit a y 2 n hy h,
          cw_miss a y 4 n (by rw [hy, h]; try rfl), cw_miss a y 5 n (by rw [hy, h]; try rfl), h]
        show cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n + 2 = cw a y 1 n + 2 * (cw a y 2 n + 1) + 4 * cw a y 4 n + 5 * cw a y 5 n
        lib_nat
      · rw [cw_miss a y 1 n (by rw [hy, h]; try rfl), cw_miss a y 2 n (by rw [hy, h]; try rfl),
          cw_hit a y 4 n hy h, cw_miss a y 5 n (by rw [hy, h]; try rfl), h]
        show cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n + 4 = cw a y 1 n + 2 * cw a y 2 n + 4 * (cw a y 4 n + 1) + 5 * cw a y 5 n
        lib_nat
      · rw [cw_miss a y 1 n (by rw [hy, h]; try rfl), cw_miss a y 2 n (by rw [hy, h]; try rfl),
          cw_miss a y 4 n (by rw [hy, h]; try rfl), cw_hit a y 5 n hy h, h]
        show cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * cw a y 5 n + 5 = cw a y 1 n + 2 * cw a y 2 n + 4 * cw a y 4 n + 5 * (cw a y 5 n + 1)
        lib_nat

end LibAccMixClass

#print axioms LibAccMixClass.cw
#print axioms LibAccMixClass.cw_hit
#print axioms LibAccMixClass.cw_miss
#print axioms LibAccMixClass.cf
#print axioms LibAccMixClass.bne
#print axioms LibAccMixClass.sw_class
