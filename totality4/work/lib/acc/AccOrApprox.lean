import lib.acc.AccDeg3
import lib.acc.AccDep2Sep
import lib.acc.AccMod2Affine
/-
  lib/acc/AccOrApprox.lean — T46 shared library, P vs NP cell 5' (round 434, approximating OR mod 3, part 1). A
  subset S of the first n positions is a 0/1 vector s; allsum n F sums F over all 2^n of them (splitting on the last
  position). lsum s x n = sum_{i<n} [s_i and x_i]. For every input x with some x_j = 1 (j < n) and every offset c,
  the number of s with lsum s x n + c ≡ 0 mod 3 is at most half of all s (or_half): when x_n = 1 the two halves
  s_n = 0, 1 shift the sum by 1, and at most one of a, a+1 is ≡ 0 (pair_le1). So the degree-2 polynomial
  (sum_{i in S} x_i)^2 mod 3 equals OR(x) for at least half of the S, for every x.
    allsum_congr, allsum_le, allsum_add, allsum_one, lsum_upd, upd_at, pair_le1, bad_succ, or_half
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccOrApprox
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDeg3 (upd)

/-- sum of F over all 0/1 vectors on the first n positions. -/
def allsum : Nat → ((Nat → Bool) → Nat) → Nat
  | 0, F => F (fun _ => false)
  | n + 1, F => allsum n (fun s => F (upd s n false)) + allsum n (fun s => F (upd s n true))

def lsum (s x : Nat → Bool) (n : Nat) : Nat := gsum (fun i => cond (s i && x i) 1 0) n

/-- number of subsets with lsum + c ≡ 0 mod 3. -/
def bad (n : Nat) (x : Nat → Bool) (c : Nat) : Nat :=
  allsum n (fun s => cond (Nat.beq (md 3 (lsum s x n + c)) 0) 1 0)

theorem allsum_congr : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), (∀ s, F s = G s) → allsum n F = allsum n G
  | 0, _, _, h => h _
  | n + 1, F, G, h => by
    show allsum n (fun s => F (upd s n false)) + allsum n (fun s => F (upd s n true))
      = allsum n (fun s => G (upd s n false)) + allsum n (fun s => G (upd s n true))
    rw [allsum_congr n _ (fun s => G (upd s n false)) (fun s => h _),
      allsum_congr n _ (fun s => G (upd s n true)) (fun s => h _)]

theorem allsum_le : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), (∀ s, F s ≤ G s) → allsum n F ≤ allsum n G
  | 0, _, _, h => h _
  | n + 1, _, _, h => Nat.add_le_add (allsum_le n _ _ (fun _ => h _)) (allsum_le n _ _ (fun _ => h _))

theorem allsum_add : ∀ (n : Nat) (F G : (Nat → Bool) → Nat),
    allsum n (fun s => F s + G s) = allsum n F + allsum n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    show allsum n (fun s => F (upd s n false) + G (upd s n false)) + allsum n (fun s => F (upd s n true) + G (upd s n true))
      = allsum n (fun s => F (upd s n false)) + allsum n (fun s => F (upd s n true))
        + (allsum n (fun s => G (upd s n false)) + allsum n (fun s => G (upd s n true)))
    rw [allsum_add n, allsum_add n]
    generalize allsum n (fun s => F (upd s n false)) = a
    generalize allsum n (fun s => F (upd s n true)) = b
    generalize allsum n (fun s => G (upd s n false)) = c
    generalize allsum n (fun s => G (upd s n true)) = d
    lib_nat

theorem allsum_one : ∀ n, allsum n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show allsum n (fun _ => 1) + allsum n (fun _ => 1) = 2 ^ n * 2
    rw [allsum_one n]
    generalize 2 ^ n = p
    lib_nat

theorem lsum_upd (s x : Nat → Bool) (n : Nat) (b : Bool) : lsum (upd s n b) x n = lsum s x n :=
  gsum_congr _ _ n (fun i hi => by
    show cond (cond (Nat.beq i n) b (s i) && x i) 1 0 = cond (s i && x i) 1 0
    rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt hi)]
    rfl)

theorem upd_at (s : Nat → Bool) (n : Nat) (b : Bool) : upd s n b n = b := by
  show cond (Nat.beq n n) b (s n) = b
  rw [beq_self n]
  rfl

theorem pair_le1 (a : Nat) : cond (Nat.beq (md 3 a) 0) 1 0 + cond (Nat.beq (md 3 (a + 1)) 0) 1 0 ≤ 1 := by
  rw [← md_add_l (by decide : 0 < 3) a 1]
  match h : md 3 a, md_lt (by decide : 0 < 3) a with
  | 0, _ => exact Nat.le_refl 1
  | 1, _ => exact Nat.zero_le 1
  | 2, _ => exact Nat.le_refl 1
  | k + 3, l => exact absurd l (Nat.not_lt_of_le (Nat.le_add_left 3 k))

theorem bad_succ (n : Nat) (x : Nat → Bool) (c : Nat) :
    bad (n + 1) x c = bad n x c + bad n x (c + cond (x n) 1 0) := by
  show allsum n (fun s => cond (Nat.beq (md 3 (lsum (upd s n false) x (n + 1) + c)) 0) 1 0)
      + allsum n (fun s => cond (Nat.beq (md 3 (lsum (upd s n true) x (n + 1) + c)) 0) 1 0) = _
  rw [allsum_congr n (fun s => cond (Nat.beq (md 3 (lsum (upd s n false) x (n + 1) + c)) 0) 1 0)
      (fun s => cond (Nat.beq (md 3 (lsum s x n + c)) 0) 1 0) (fun s => by
        show cond (Nat.beq (md 3 (lsum (upd s n false) x n + cond (upd s n false n && x n) 1 0 + c)) 0) 1 0 = _
        rw [lsum_upd, upd_at]
        show cond (Nat.beq (md 3 (lsum s x n + 0 + c)) 0) 1 0 = _
        rw [Nat.add_zero]),
    allsum_congr n (fun s => cond (Nat.beq (md 3 (lsum (upd s n true) x (n + 1) + c)) 0) 1 0)
      (fun s => cond (Nat.beq (md 3 (lsum s x n + (c + cond (x n) 1 0))) 0) 1 0) (fun s => by
        show cond (Nat.beq (md 3 (lsum (upd s n true) x n + cond (upd s n true n && x n) 1 0 + c)) 0) 1 0 = _
        rw [lsum_upd, upd_at]
        show cond (Nat.beq (md 3 (lsum s x n + cond (x n) 1 0 + c)) 0) 1 0 = _
        rw [Nat.add_assoc, Nat.add_comm (cond (x n) 1 0) c])]
  rfl

/-- **At most half of the subsets miss a nonzero input.** -/
theorem or_half : ∀ (n : Nat) (x : Nat → Bool) (c j : Nat), j < n → x j = true → 2 * bad n x c ≤ 2 ^ n
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, x, c, j, hj, hx => by
    rw [bad_succ]
    cases hn : x n with
    | true =>
      show 2 * (bad n x c + bad n x (c + 1)) ≤ 2 ^ n * 2
      have h1 : bad n x c + bad n x (c + 1) ≤ 2 ^ n := by
        rw [← allsum_one n]
        show allsum n _ + allsum n _ ≤ _
        rw [← allsum_add]
        exact allsum_le n _ _ (fun s => by
          show cond (Nat.beq (md 3 (lsum s x n + c)) 0) 1 0 + cond (Nat.beq (md 3 (lsum s x n + (c + 1))) 0) 1 0 ≤ 1
          rw [← Nat.add_assoc]
          exact pair_le1 _)
      have := Nat.mul_le_mul_left 2 h1
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      exact Nat.mul_comm 2 _
    | false =>
      show 2 * (bad n x c + bad n x (c + 0)) ≤ 2 ^ n * 2
      have hj' : j < n := by
        match Nat.lt_or_ge j n with
        | .inl l => exact l
        | .inr g =>
          have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
          rw [e, hn] at hx
          exact Bool.noConfusion hx
      have ih := or_half n x c j hj' hx
      have e2 : 2 * (bad n x c + bad n x (c + 0)) = 2 * bad n x c + 2 * bad n x c := by
        show 2 * (bad n x c + bad n x c) = _
        generalize bad n x c = b
        lib_nat
      rw [e2]
      refine Nat.le_trans (Nat.add_le_add ih ih) (Nat.le_of_eq ?_)
      generalize 2 ^ n = p
      lib_nat

end LibAccOrApprox

#print axioms LibAccOrApprox.allsum_congr
#print axioms LibAccOrApprox.allsum_le
#print axioms LibAccOrApprox.allsum_add
#print axioms LibAccOrApprox.allsum_one
#print axioms LibAccOrApprox.lsum_upd
#print axioms LibAccOrApprox.upd_at
#print axioms LibAccOrApprox.pair_le1
#print axioms LibAccOrApprox.bad_succ
#print axioms LibAccOrApprox.or_half
