/-
  lib/acc/AccZs4Q.lean — T46 shared library, P vs NP cell 5' (round 1353, zs4_hard quadratic ladder Q2).
  compose: given m disjoint blocks, each a chosen input e i plus a rest set R i (0/1 entries) whose sum with g (e i) is
  0 mod 6 in every coordinate t < B and whose size plus one is 0 mod 4, and given block-index sets P, M (P i + M i <= 1)
  with sum (P i + 5 M i) g (e i) = 0 mod 6 and sum (P i + 3 M i) = 2 mod 4 (the output of AccZ6Jzs.jzs4 on the vectors
  g (e i)), the input set x j = sum_i (P i [j = e i] + M i R i j) is 0/1, sums to 0 mod 6 in every coordinate, and has
  size 2 mod 4. This is step (4) of round 1352: a zero-sum point whose second count bit is 1.
    dlt (definition); beq_ne, beq_self, sum_dlt0, sum_dlt, sum_mulr, sum_md, compose
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Jzs
namespace LibAccZs4Q
set_option autoImplicit false
open LibMod (md md_add md_add_l md_add_r md_add_mul md_mul_r md_mul_l)
open LibAccCoverB (sumN sum_add sum_le sum_swap)
open LibAccTernPar (sum_congr)

/-- the indicator of j = e. -/
def dlt (j e : Nat) : Nat := cond (Nat.beq j e) 1 0

theorem beq_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => by show Nat.beq a a = true; exact beq_self a

theorem sum_dlt0 (e : Nat) (f : Nat → Nat) : ∀ n, n ≤ e → sumN (fun j => dlt j e * f j) n = 0
  | 0, _ => rfl
  | k + 1, h => by
    show sumN (fun j => dlt j e * f j) k + dlt k e * f k = 0
    have hk : k ≠ e := fun q => Nat.lt_irrefl k (q ▸ h)
    rw [sum_dlt0 e f k (Nat.le_of_succ_le h)]
    show 0 + cond (Nat.beq k e) 1 0 * f k = 0
    rw [beq_ne k e hk]
    show 0 + 0 * f k = 0
    rw [Nat.zero_mul]

theorem sum_dlt (e : Nat) (f : Nat → Nat) : ∀ n, e < n → sumN (fun j => dlt j e * f j) n = f e
  | 0, h => absurd h (Nat.not_lt_zero e)
  | k + 1, h => by
    show sumN (fun j => dlt j e * f j) k + dlt k e * f k = f e
    match Nat.lt_or_ge e k with
    | .inl l =>
      rw [sum_dlt e f k l]
      show f e + cond (Nat.beq k e) 1 0 * f k = f e
      rw [beq_ne k e (fun q => Nat.lt_irrefl e (q ▸ l))]
      show f e + 0 * f k = f e
      rw [Nat.zero_mul, Nat.add_zero]
    | .inr g =>
      have hk : k = e := Nat.le_antisymm g (Nat.le_of_lt_succ h)
      rw [sum_dlt0 e f k g, hk]
      show 0 + cond (Nat.beq e e) 1 0 * f e = f e
      rw [beq_self]
      show 0 + 1 * f e = f e
      rw [Nat.one_mul, Nat.zero_add]

theorem sum_mulr (f : Nat → Nat) (c : Nat) : ∀ m, sumN f m * c = sumN (fun i => f i * c) m
  | 0 => Nat.zero_mul c
  | k + 1 => by
    show (sumN f k + f k) * c = sumN (fun i => f i * c) k + f k * c
    have d : (sumN f k + f k) * c = sumN f k * c + f k * c := by lib_nat
    rw [d, sum_mulr f c k]

theorem sum_md (q : Nat) (hq : 0 < q) (f h : Nat → Nat) : ∀ m, (∀ i, i < m → md q (f i) = md q (h i)) →
    md q (sumN f m) = md q (sumN h m)
  | 0, _ => rfl
  | k + 1, H => by
    show md q (sumN f k + f k) = md q (sumN h k + h k)
    rw [md_add hq, sum_md q hq f h k (fun i hi => H i (Nat.lt_succ_of_lt hi)), H k (Nat.lt_succ_self k), ← md_add hq]

theorem mul_le1 (p a : Nat) (h : p ≤ 1) : p * a ≤ a := by
  have := Nat.mul_le_mul_right a h
  rw [Nat.one_mul] at this
  exact this

theorem five (S g : Nat) (h : md 6 (S + g) = 0) : md 6 S = md 6 (5 * g) := by
  have e1 : md 6 (S + 6 * g) = md 6 S := md_add_mul (by decide) S g
  have e2 : S + 6 * g = (S + g) + 5 * g := by lib_nat
  rw [e2, ← md_add_l (by decide) (S + g) (5 * g), h, Nat.zero_add] at e1
  exact e1.symm

theorem three (S : Nat) (h : md 4 (S + 1) = 0) : md 4 S = 3 := by
  have e1 : md 4 (S + 4 * 1) = md 4 S := md_add_mul (by decide) S 1
  have e2 : S + 4 * 1 = (S + 1) + 3 := by lib_nat
  rw [e2, ← md_add_l (by decide), h] at e1
  exact e1.symm

/-- **Composition of blocks with a signed zero-sum.** -/
theorem compose (n m B : Nat) (g : Nat → Nat → Nat) (e : Nat → Nat) (R : Nat → Nat → Nat) (P M : Nat → Nat)
    (hPM : ∀ i, P i + M i ≤ 1)
    (hdis : ∀ j, j < n → sumN (fun i => dlt j (e i) + R i j) m ≤ 1)
    (he : ∀ i, i < m → e i < n)
    (hz : ∀ i, i < m → ∀ t, t < B → md 6 (sumN (fun j => R i j * g j t) n + g (e i) t) = 0)
    (hs : ∀ i, i < m → md 4 (sumN (fun j => R i j) n + 1) = 0)
    (hP : ∀ t, t < B → md 6 (sumN (fun i => (P i + 5 * M i) * g (e i) t) m) = 0)
    (hQ : md 4 (sumN (fun i => P i + 3 * M i) m) = 2) :
    (∀ j, j < n → sumN (fun i => P i * dlt j (e i) + M i * R i j) m ≤ 1) ∧
    (∀ t, t < B → md 6 (sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m * g j t) n) = 0) ∧
    md 4 (sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m) n) = 2 := by
  have hP1 : ∀ i, P i ≤ 1 := fun i => Nat.le_trans (Nat.le_add_right _ _) (hPM i)
  have hM1 : ∀ i, M i ≤ 1 := fun i => Nat.le_trans (Nat.le_add_left _ _) (hPM i)
  refine ⟨fun j hj => ?_, fun t ht => ?_, ?_⟩
  · refine Nat.le_trans (sum_le _ _ m (fun i _ => ?_)) (hdis j hj)
    exact Nat.add_le_add (mul_le1 _ _ (hP1 i)) (mul_le1 _ _ (hM1 i))
  · have e1 : sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m * g j t) n =
        sumN (fun i => P i * g (e i) t + M i * sumN (fun j => R i j * g j t) n) m := by
      rw [sum_congr _ (fun j => sumN (fun i => (P i * dlt j (e i) + M i * R i j) * g j t) m) n
        (fun j _ => sum_mulr _ _ m), sum_swap]
      refine sum_congr _ _ m (fun i hi => ?_)
      rw [sum_congr _ (fun j => P i * (dlt j (e i) * g j t) + M i * (R i j * g j t)) n (fun j _ => by lib_nat),
        sum_add, ← sum_mulL (P i), ← sum_mulL (M i), sum_dlt (e i) (fun j => g j t) n (he i hi)]
    rw [e1, sum_md 6 (by decide) _ (fun i => (P i + 5 * M i) * g (e i) t) m (fun i hi => ?_)]
    · exact hP t ht
    · rw [← md_add_r (by decide) (P i * g (e i) t), ← md_mul_r (by decide) (M i), five _ _ (hz i hi t ht),
        md_mul_r (by decide), md_add_r (by decide)]
      exact congrArg (md 6) (by lib_nat)
  · have e1 : sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m) n =
        sumN (fun i => P i + M i * sumN (fun j => R i j) n) m := by
      rw [sum_swap]
      refine sum_congr _ _ m (fun i hi => ?_)
      rw [sum_congr _ (fun j => P i * (dlt j (e i) * 1) + M i * R i j) n (fun j _ => by lib_nat),
        sum_add, ← sum_mulL (P i), ← sum_mulL (M i), sum_dlt (e i) (fun _ => 1) n (he i hi), Nat.mul_one]
    rw [e1, sum_md 4 (by decide) _ (fun i => P i + 3 * M i) m (fun i hi => ?_)]
    · exact hQ
    · rw [← md_add_r (by decide) (P i), ← md_mul_r (by decide) (M i), three _ (hs i hi), md_add_r (by decide)]
      exact congrArg (md 4) (by lib_nat)
where
  sum_mulL (c : Nat) (f : Nat → Nat) : c * sumN f n = sumN (fun j => c * f j) n := by
    rw [Nat.mul_comm, sum_mulr]
    exact sum_congr _ _ n (fun j _ => Nat.mul_comm _ _)

end LibAccZs4Q

#print axioms LibAccZs4Q.beq_ne
#print axioms LibAccZs4Q.beq_self
#print axioms LibAccZs4Q.sum_dlt0
#print axioms LibAccZs4Q.sum_dlt
#print axioms LibAccZs4Q.sum_mulr
#print axioms LibAccZs4Q.sum_md
#print axioms LibAccZs4Q.mul_le1
#print axioms LibAccZs4Q.five
#print axioms LibAccZs4Q.three
#print axioms LibAccZs4Q.compose
