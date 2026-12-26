/-
  lib/acc/AccModFlip.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 126: a MOD_2 gate over
  variable leaves stays non-constant as long as one of its variables is free — flipping any one variable flips its
  value (par_flip, mod_flip). An AND gate becomes constant as soon as one input is fixed to 0, so a random restriction
  kills AND gates with probability close to 1 but a MOD gate only when every input is fixed: the exact reason
  restrictions do not shrink ACC formulas (Γ_ACC = 1, rounds 89/115, wall W12).
    beq_self, beq_lt, beq_gt, upd, par_congr, par_flip, mod_flip
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParLin

namespace LibAccModFlip
open LibAccMagLocal LibAccMagDnf2 LibAccParLin

theorem beq_self : ∀ n, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : ∀ i j, i < j → Nat.beq i j = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, j + 1, h => beq_lt i j (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : ∀ i j, j < i → Nat.beq i j = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | i + 1, j + 1, h => beq_gt i j (Nat.lt_of_succ_lt_succ h)

/-- flip variable j. -/
def upd (x : Nat → Bool) (j : Nat) : Nat → Bool := fun i =>
  match Nat.beq i j with
  | true => !x i
  | false => x i

theorem par_congr (x y : Nat → Bool) : ∀ n, (∀ i, i < n → x i = y i) → par x n = par y n
  | 0, _ => rfl
  | n + 1, h => by
    show xor (x n) (par x n) = xor (y n) (par y n)
    rw [h n (Nat.lt_succ_self n), par_congr x y n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem par_flip (x : Nat → Bool) (j : Nat) : ∀ n, j < n → par (upd x j) n = !par x n
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show xor (upd x j n) (par (upd x j) n) = !(xor (x n) (par x n))
    match Nat.lt_or_ge j n with
    | Or.inl hj =>
      have e1 : upd x j n = x n := by
        show (match Nat.beq n j with | true => !x n | false => x n) = x n
        rw [beq_gt n j hj]
      rw [e1, par_flip x j n hj]
      match x n, par x n with
      | true, true => rfl
      | true, false => rfl
      | false, true => rfl
      | false, false => rfl
    | Or.inr hj =>
      have ej : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hj
      have e1 : upd x j n = !x n := by
        show (match Nat.beq n j with | true => !x n | false => x n) = !x n
        rw [ej, beq_self n]
      have e2 : par (upd x j) n = par x n := par_congr _ _ n (fun i hi => by
        show (match Nat.beq i j with | true => !x i | false => x i) = x i
        rw [ej, beq_lt i n hi])
      rw [e1, e2]
      match x n, par x n with
      | true, true => rfl
      | true, false => rfl
      | false, true => rfl
      | false, false => rfl

/-- **A MOD_2 gate flips with any one of its variables.** -/
theorem mod_flip (O : List Bool → Bool) (x : Nat → Bool) (j n : Nat) (h : j < n) :
    evO O (upd x j) (.modG 2 (vl n)) = !evO O x (.modG 2 (vl n)) := by
  rw [par_formula, par_formula]
  exact par_flip x j n h

end LibAccModFlip

#print axioms LibAccModFlip.beq_self
#print axioms LibAccModFlip.beq_lt
#print axioms LibAccModFlip.beq_gt
#print axioms LibAccModFlip.par_congr
#print axioms LibAccModFlip.par_flip
#print axioms LibAccModFlip.mod_flip
