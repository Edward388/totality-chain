/-
  lib/acc/AccGramF2.lean — T46 shared library, P vs NP cell 5' (round 1261, ladder J1 for the joint zero-sum lemma).
  gram_le: rows A 0, ..., A (M-1) of length n whose Gram matrix (inner products sumN of A i j * A i' j) is the
  identity mod 2 number at most n. Proof: a nontrivial F_2 dependency of n + 1 rows (AccDepModP.dep_modp) paired
  with row i0 gives 0 = c i0 = 1 mod 2 (sum swap). Used for odd_dep (odd-support signed dependencies in F_3^m).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepModP
import lib.acc.AccCoverB
import lib.acc.AccSDav6
import lib.acc.AccTypeWiresN
import lib.acc.AccBBR
namespace LibAccGramF2
open LibMod (md md_add md_mul_l md_mul_r md_add_l md_add_r md_lt md_of_lt)
open LibAccDepModP (natS dep_modp)
open LibAccCoverB (sumN sum_swap sum_add)

theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1

theorem natS_rng (f : Nat → Nat) : ∀ n : Nat, natS f (LibSum.rng n) = sumN f n
  | 0 => rfl
  | n + 1 => by
    show natS f (LibSum.rng n ++ [n]) = sumN f n + f n
    rw [LibAccSDav6.natS_app, natS_rng f n]
    show sumN f n + (f n + 0) = sumN f n + f n
    rfl

theorem md2_sum (f g : Nat → Nat) : ∀ n : Nat, (∀ i, i < n → md 2 (f i) = md 2 (g i)) →
    md 2 (sumN f n) = md 2 (sumN g n)
  | 0, _ => rfl
  | n + 1, h => by
    show md 2 (sumN f n + f n) = md 2 (sumN g n + g n)
    rw [md_add two_pos, md2_sum f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
      ← md_add two_pos]

theorem sum_mul_r (f : Nat → Nat) (a : Nat) : ∀ n : Nat, sumN f n * a = sumN (fun i => f i * a) n
  | 0 => Nat.zero_mul a
  | n + 1 => by
    show (sumN f n + f n) * a = sumN (fun i => f i * a) n + f n * a
    rw [LibAccTypeWires.add_mul_l, sum_mul_r f a n]

theorem sum_single (i0 : Nat) : ∀ n : Nat, i0 < n → sumN (fun i => cond (Nat.beq i i0) 1 0) n = 1
  | 0, h => absurd h (Nat.not_lt_zero i0)
  | n + 1, h => by
    show sumN (fun i => cond (Nat.beq i i0) 1 0) n + cond (Nat.beq n i0) 1 0 = 1
    cases Nat.lt_or_ge i0 n with
    | inl l =>
      rw [sum_single i0 n l, LibAccTypeWiresN.beq_ne (Nat.ne_of_gt l)]; rfl
    | inr g =>
      have e : i0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e, LibMod.beq_self i0, sum_zero i0 (Nat.le_refl i0)]; rfl
where
  sum_zero : ∀ m : Nat, m ≤ i0 → sumN (fun i => cond (Nat.beq i i0) 1 0) m = 0
    | 0, _ => rfl
    | m + 1, hm => by
      show sumN (fun i => cond (Nat.beq i i0) 1 0) m + cond (Nat.beq m i0) 1 0 = 0
      rw [sum_zero m (Nat.le_of_succ_le hm), LibAccTypeWiresN.beq_ne (Nat.ne_of_lt hm)]; rfl

theorem one_of (c : Nat) (h1 : c < 2) (h2 : c ≠ 0) : c = 1 :=
  match c, h1, h2 with
  | 0, _, h2 => absurd rfl h2
  | 1, _, _ => rfl
  | k + 2, h1, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h1)) (Nat.not_lt_zero k)

/-- Inner product of rows i and i' over the first n coordinates. -/
def gram (A : Nat → Nat → Nat) (n i i' : Nat) : Nat := sumN (fun j => A i j * A i' j) n

/-- **gram_le.** Rows A 0, ..., A (M-1) of length n whose Gram matrix is the identity mod 2 number at most n. -/
theorem gram_le (n M : Nat) (A : Nat → Nat → Nat)
    (hd : ∀ i, i < M → md 2 (gram A n i i) = 1)
    (ho : ∀ i i', i < M → i' < M → i ≠ i' → md 2 (gram A n i i') = 0) : M ≤ n := by
  cases Nat.lt_or_ge n M with
  | inr h => exact h
  | inl hlt =>
    exfalso
    obtain ⟨c, hc2, ⟨i0, hi0, hc0⟩, hdep⟩ := dep_modp 1 (Nat.le_refl 1) LibAccBBR.prime1_one n A
    have hc1 : c i0 = 1 := one_of (c i0) (hc2 i0) hc0
    have hM : ∀ i, i < n + 1 → i < M := fun i hi => Nat.lt_of_lt_of_le hi hlt
    -- Q = sum_j (sum_i c i * A i j) * A i0 j
    have q0 : md 2 (sumN (fun j => sumN (fun i => c i * A i j) (n + 1) * A i0 j) n) = 0 := by
      rw [md2_sum _ (fun _ => 0) n (fun j hj => by
        rw [← md_mul_l two_pos, ← natS_rng, hdep j hj, Nat.zero_mul])]
      exact sum0 n
    have q1 : sumN (fun j => sumN (fun i => c i * A i j) (n + 1) * A i0 j) n
        = sumN (fun i => c i * gram A n i i0) (n + 1) := by
      have e1 : sumN (fun j => sumN (fun i => c i * A i j) (n + 1) * A i0 j) n
          = sumN (fun j => sumN (fun i => c i * A i j * A i0 j) (n + 1)) n :=
        sum_congr _ _ n (fun j _ => sum_mul_r _ _ _)
      rw [e1, sum_swap (fun j i => c i * A i j * A i0 j) (n + 1) n]
      exact sum_congr _ _ (n + 1) (fun i _ => by
        unfold gram
        rw [show c i * sumN (fun j => A i j * A i0 j) n = sumN (fun j => A i j * A i0 j) n * c i from Nat.mul_comm _ _,
          sum_mul_r]
        exact sum_congr _ _ n (fun j _ => by
          show c i * A i j * A i0 j = A i j * A i0 j * c i
          lib_nat))
    have q2 : md 2 (sumN (fun i => c i * gram A n i i0) (n + 1)) = 1 := by
      rw [md2_sum _ (fun i => cond (Nat.beq i i0) 1 0) (n + 1) (fun i hi => by
        cases hb : Nat.beq i i0
        · have hne : i ≠ i0 := fun e => by rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
          rw [← md_mul_r two_pos, ho i i0 (hM i hi) (hM i0 hi0) hne, Nat.mul_zero]; rfl
        · have e : i = i0 := LibMod.beq_true hb
          rw [e, hc1, Nat.one_mul, hd i0 (hM i0 hi0)]; rfl)]
      rw [sum_single i0 (n + 1) hi0]; rfl
    rw [q1, q2] at q0
    exact Nat.noConfusion q0
where
  sum0 : ∀ m : Nat, md 2 (sumN (fun _ => 0) m) = 0
    | 0 => rfl
    | m + 1 => by show md 2 (sumN (fun _ => 0) m + 0) = 0; exact sum0 m
  sum_congr (f g : Nat → Nat) : ∀ m : Nat, (∀ i, i < m → f i = g i) → sumN f m = sumN g m
    | 0, _ => rfl
    | m + 1, h => by
      show sumN f m + f m = sumN g m + g m
      rw [sum_congr f g m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

end LibAccGramF2

#print axioms LibAccGramF2.two_pos
#print axioms LibAccGramF2.natS_rng
#print axioms LibAccGramF2.md2_sum
#print axioms LibAccGramF2.sum_mul_r
#print axioms LibAccGramF2.sum_single
#print axioms LibAccGramF2.one_of
#print axioms LibAccGramF2.gram_le
