/-
  lib/SU2LevelStab.lean — T46 shared library: the stable range of the SU(2) level k fusion chains. Once twice the level
  is at least the sum of all labels, the genus 0 counts no longer depend on the level (lib/SU2LevelChain, SU2LevelSurf).
    fus_stable     i + j + n ≤ 2k  ->  fus (k + 1) i j n = fus k i j n
    fus_sharp      i, j, n ≤ k + 1 and i + j + n = 2k + 2  ->  fus k i j n = 0 and fus (k + 1) i j n = 1
    Ch_far         i > Σl + n  ->  Ch k l i n = 0
    Ch_stable      i + Σl + n ≤ 2k  ->  Ch (k + 1) l i n = Ch k l i n
    Ch_stable_le   the same for k and k + d
    Sf_zero, Sf_stable    the count on the sphere with labels l and n, for Σl + n ≤ 2k
    stab_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelMono
import lib.DegBound

namespace LibSU2LevelStab
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelChain LibSU2LevelHandle LibSU2LevelSurf
open LibDegBound (sumL)

theorem fus_stable (k i j n : Nat) (h : i + j + n ≤ k + k) : fus (k + 1) i j n = fus k i j n := by
  rw [fus_in k i j n h, fus_in (k + 1) i j n (Nat.le_trans h (by lib_natb_le))]

/-- **The range is optimal for a single vertex.** -/
theorem fus_sharp (k i j n : Nat) (hi : i ≤ k + 1) (hj : j ≤ k + 1) (hn : n ≤ k + 1) (h : i + j + n = k + 1 + (k + 1)) :
    fus k i j n = 0 ∧ fus (k + 1) i j n = 1 := by
  refine ⟨fus_out k i j n (by rw [h]; show k + k + 1 ≤ _; lib_natb_le), ?_⟩
  rw [fus_in (k + 1) i j n (Nat.le_of_eq h)]; exact cg_full (k + 1) i j n hi hj hn h

/-- **A chain cannot lower a label by more than the sum of its labels.** -/
theorem Ch_far (k : Nat) : ∀ l i n, sumL l + n < i → Ch k l i n = 0
  | [], i, n, h => dl_ne i n (fun e => by
      have h' : 0 + n < i := h
      rw [Nat.zero_add, e] at h'; exact Nat.lt_irrefl n h')
  | a :: l, i, n, h => by
    refine sN_zero _ _ (fun m _ => ?_)
    match Nat.lt_or_ge (sumL l + n) m with
    | Or.inl h1 => rw [Ch_far k l m n h1]; rfl
    | Or.inr h1 =>
      have h' : a + sumL l + n + 1 ≤ i := h
      have e : cg i a m = 0 := by
        rw [cg_comm i a m]
        exact cg_far_j a i m (by show a + m + 1 ≤ i; lib_natb_le [h1, h'])
      rw [fus_of_zero k i a m e, Nat.zero_mul]

/-- **Stable range: i + Σl + n ≤ 2k.** -/
theorem Ch_stable (k : Nat) : ∀ l i n, i + sumL l + n ≤ k + k → Ch (k + 1) l i n = Ch k l i n
  | [], _, _, _ => rfl
  | a :: l, i, n, h => by
    have h' : i + (a + sumL l) + n ≤ k + k := h
    have term : ∀ m, fus (k + 1) i a m * Ch (k + 1) l m n = fus k i a m * Ch k l m n := fun m => by
      match Nat.lt_or_ge (i + a) m with
      | Or.inl h1 => rw [fus_of_zero _ i a m (cg_far_n i a m h1), fus_of_zero _ i a m (cg_far_n i a m h1), Nat.zero_mul, Nat.zero_mul]
      | Or.inr h1 =>
        match Nat.lt_or_ge (sumL l + n) m with
        | Or.inl h2 => rw [Ch_far (k + 1) l m n h2, Ch_far k l m n h2, Nat.mul_zero, Nat.mul_zero]
        | Or.inr h2 => rw [fus_stable k i a m (by lib_natb_le [h2, h']), Ch_stable k l m n (by lib_natb_le [h1, h'])]
    show sN (fun m => fus (k + 1) i a m * Ch (k + 1) l m n) (k + 1) + fus (k + 1) i a (k + 1) * Ch (k + 1) l (k + 1) n = _
    rw [sN_congr _ _ term (k + 1), term (k + 1), fus_wall_n k i a, Nat.zero_mul]; rfl

theorem Ch_stable_le (k : Nat) (l : List Nat) (i n : Nat) (h : i + sumL l + n ≤ k + k) : ∀ d, Ch (k + d) l i n = Ch k l i n
  | 0 => rfl
  | d + 1 => (Ch_stable (k + d) l i n (Nat.le_trans h (by lib_natb_le))).trans (Ch_stable_le k l i n h d)

/-- The sphere: no handles. -/
theorem Sf_zero (k : Nat) (l : List Nat) (n : Nat) : Sf k 0 l n = Ch k l 0 n := by
  show sN (fun m => dl 0 m * Ch k l m n) (k + 1) = _
  rw [sN_congr _ (fun m => Ch k l m n * dl m 0) (fun m => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm])]
  exact (sum_delta (fun m => Ch k l m n) 0 k).1 (Nat.zero_le k)

/-- **The count on the sphere does not depend on the level once Σl + n ≤ 2k.** -/
theorem Sf_stable (k : Nat) (l : List Nat) (n : Nat) (h : sumL l + n ≤ k + k) (d : Nat) : Sf (k + d) 0 l n = Sf k 0 l n := by
  rw [Sf_zero, Sf_zero]
  exact Ch_stable_le k l 0 n (by rw [Nat.zero_add]; exact h) d

/-- **Spot checks: four labels 1 and four labels 2.** -/
theorem stab_check : Sf 1 0 [1, 1, 1] 1 = 1 ∧ Sf 2 0 [1, 1, 1] 1 = 2 ∧ Sf 3 0 [1, 1, 1] 1 = 2 ∧
    Sf 3 0 [2, 2, 2] 2 = 2 ∧ Sf 4 0 [2, 2, 2] 2 = 3 ∧ Sf 5 0 [2, 2, 2] 2 = 3 := by decide

end LibSU2LevelStab

#print axioms LibSU2LevelStab.fus_stable
#print axioms LibSU2LevelStab.fus_sharp
#print axioms LibSU2LevelStab.Ch_far
#print axioms LibSU2LevelStab.Ch_stable
#print axioms LibSU2LevelStab.Ch_stable_le
#print axioms LibSU2LevelStab.Sf_zero
#print axioms LibSU2LevelStab.Sf_stable
#print axioms LibSU2LevelStab.stab_check
