import lib.ModN
/-
  lib/acc/AccCrt6.lean — T46 shared library, P vs NP cell 5' (round 425, wall W60: indicators mod 6 as polynomials).
  By the Chinese remainder theorem, y ≡ v mod 6 iff y ≡ v mod 2 and y ≡ v mod 3 (crt6, via md2_6, md3_6 and a
  check over residues). The two factors are polynomials: [y ≡ v mod 2] = (1 + y + v) mod 2 (ind2) and, by Fermat,
  [y ≡ v mod 3] = (1 + 2 (y + 2v)^2) mod 3 (ind3). So an indicator bottom gate [sum_j a_j x_j ≡ v mod 6] is the
  product of a linear form mod 2 and a quadratic form mod 3 of the inputs.
    md2_6, md3_6, crt6_res, crt6, ind2_res, ind2, ind3_res, ind3
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCrt6
open LibMod

theorem md2_6 (y : Nat) : md 2 (md 6 y) = md 2 y := by
  have e := spec 6 y
  have : y = md 6 y + 2 * (3 * dv 6 y) := by
    refine e.trans ?_
    generalize dv 6 y = d
    generalize md 6 y = m
    lib_nat
  conv => rhs; rw [this]
  rw [md_add_mul (by decide : 0 < 2)]

theorem md3_6 (y : Nat) : md 3 (md 6 y) = md 3 y := by
  have e := spec 6 y
  have : y = md 6 y + 3 * (2 * dv 6 y) := by
    refine e.trans ?_
    generalize dv 6 y = d
    generalize md 6 y = m
    lib_nat
  conv => rhs; rw [this]
  rw [md_add_mul (by decide : 0 < 3)]

theorem crt6_res : ∀ a b, a < 6 → b < 6 →
    Nat.beq a b = (Nat.beq (md 2 a) (md 2 b) && Nat.beq (md 3 a) (md 3 b))
  | 0, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | 1, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | 2, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | 3, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | 4, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | 5, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))
  | k + 6, _, h, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

/-- **CRT for the indicator mod 6.** -/
theorem crt6 (y v : Nat) :
    Nat.beq (md 6 y) (md 6 v) = (Nat.beq (md 2 y) (md 2 v) && Nat.beq (md 3 y) (md 3 v)) := by
  rw [crt6_res _ _ (md_lt (by decide : 0 < 6) y) (md_lt (by decide : 0 < 6) v), md2_6, md2_6, md3_6, md3_6]

theorem ind2_res : ∀ a b, a < 2 → b < 2 → cond (Nat.beq a b) 1 0 = md 2 (1 + a + b)
  | 0, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | 1, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))
  | k + 2, _, h, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- **The indicator mod 2 is linear.** -/
theorem ind2 (y v : Nat) : cond (Nat.beq (md 2 y) (md 2 v)) 1 0 = md 2 (1 + y + v) := by
  rw [ind2_res _ _ (md_lt (by decide : 0 < 2) y) (md_lt (by decide : 0 < 2) v),
    md_add_r (by decide : 0 < 2), ← md_add_l (by decide : 0 < 2) (1 + md 2 y),
    md_add_r (by decide : 0 < 2) 1, md_add_l (by decide : 0 < 2)]

theorem ind3_res : ∀ a b, a < 3 → b < 3 → cond (Nat.beq a b) 1 0 = md 3 (1 + 2 * ((a + 2 * b) * (a + 2 * b)))
  | 0, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  | 1, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  | 2, b, _, hb => match b, hb with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  | k + 3, _, h, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))

/-- **The indicator mod 3 is quadratic (Fermat).** -/
theorem ind3 (y v : Nat) : cond (Nat.beq (md 3 y) (md 3 v)) 1 0 = md 3 (1 + 2 * ((y + 2 * v) * (y + 2 * v))) := by
  rw [ind3_res _ _ (md_lt (by decide : 0 < 3) y) (md_lt (by decide : 0 < 3) v)]
  have h : md 3 (md 3 y + 2 * md 3 v) = md 3 (y + 2 * v) := by
    rw [md_add_l (by decide : 0 < 3), ← md_add_r (by decide : 0 < 3) y (2 * md 3 v), md_mul_r (by decide : 0 < 3),
      md_add_r (by decide : 0 < 3)]
  have k : md 3 (2 * ((md 3 y + 2 * md 3 v) * (md 3 y + 2 * md 3 v))) = md 3 (2 * ((y + 2 * v) * (y + 2 * v))) := by
    rw [← md_mul_r (by decide : 0 < 3) 2 ((md 3 y + 2 * md 3 v) * (md 3 y + 2 * md 3 v)),
      md_mul (by decide : 0 < 3) (md 3 y + 2 * md 3 v) (md 3 y + 2 * md 3 v), h,
      ← md_mul (by decide : 0 < 3) (y + 2 * v) (y + 2 * v), md_mul_r (by decide : 0 < 3)]
  rw [← md_add_r (by decide : 0 < 3) 1 (2 * ((md 3 y + 2 * md 3 v) * (md 3 y + 2 * md 3 v))), k,
    md_add_r (by decide : 0 < 3)]

end LibAccCrt6

#print axioms LibAccCrt6.md2_6
#print axioms LibAccCrt6.md3_6
#print axioms LibAccCrt6.crt6_res
#print axioms LibAccCrt6.crt6
#print axioms LibAccCrt6.ind2_res
#print axioms LibAccCrt6.ind2
#print axioms LibAccCrt6.ind3_res
#print axioms LibAccCrt6.ind3
