/-
  lib/SU2LevelGenus.lean — T46 shared library: the sum of all level-k fusion coefficients of SU(2) (lib/SU2LevelCG),
  i.e. the number of admissible labels of the theta graph (genus 2), is C(k + 3, 3).
    delta1       Σ_(n≤R) [a = n] = 1 for a ≤ R and 0 for a > R
    fus_ss       n ≤ k + 1  ->  fus (k+1) (i+1) (j+1) n = fus k i j n + [i + j + 2 = n]
    corner       i + i' = k  ->  Σ_(j≤k) Σ_(n≤k+1) [i + j + 2 = n] = i'
    corners      Σ_(i≤k) of these = C(k+1, 2)
    Th           Σ_(i,j,n≤k) fus k i j n
    Th_succ      Th (k+1) = Th k + (2k + 3) + C(k+1, 2)
    theta        Th k = C(k+3, 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelCur
import lib.SU2LevelCount
import lib.BinomRem

namespace LibSU2LevelGenus
open LibBinom LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelMoments LibSU2PathTot LibSU2LevelFree LibSU2LevelCount
  LibSU2LevelCG LibSU2LevelRing

/-- **Sum of a delta.** -/
theorem delta1 (a R : Nat) : (a ≤ R → sN (dl a) (R + 1) = 1) ∧ (R < a → sN (dl a) (R + 1) = 0) := by
  have e : sN (dl a) (R + 1) = sN (fun n => 1 * dl n a) (R + 1) :=
    sN_congr _ _ (fun n => by rw [LibSU2PathSym.dl_symm, Nat.one_mul]) (R + 1)
  have s := sum_delta (fun _ => 1) a R
  exact ⟨fun h => e.trans (s.1 h), fun h => e.trans (s.2 h)⟩

/-- **From level k to level k + 1.** -/
theorem fus_ss (k i j n : Nat) (hn : n ≤ k + 1) : fus (k + 1) (i + 1) (j + 1) n = fus k i j n + dl (i + j + 2) n := by
  have e1 : i + 1 + (j + 1) + n = i + j + n + 2 := by lib_nat
  have e2 : k + 1 + (k + 1) = k + k + 2 := by lib_nat
  match Nat.lt_or_ge (k + k) (i + j + n) with
  | Or.inr h =>
    rw [fus_in k i j n h, fus_in (k + 1) (i + 1) (j + 1) n (by rw [e1, e2]; exact Nat.add_le_add_right h 2), cg_s]
  | Or.inl h =>
    rw [fus_out k i j n h, fus_out (k + 1) (i + 1) (j + 1) n (by rw [e1, e2]; exact Nat.add_lt_add_right h 2),
      dl_ne (i + j + 2) n (fun e => by
        subst e
        have h1 : i + j + 1 ≤ k := Nat.le_of_succ_le_succ hn
        have h2 : i + j + (i + j + 2) ≤ k + k := by
          rw [show i + j + (i + j + 2) = i + j + 1 + (i + j + 1) by lib_nat]; exact Nat.add_le_add h1 h1
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h h2))]

/-- **The corner terms for fixed i.** -/
theorem corner (k i i' : Nat) (h : i + i' = k) : sN (fun j => sN (dl (i + j + 2)) (k + 2)) (k + 1) = i' := by
  rw [show k + 1 = i' + (i + 1) by rw [← h]; lib_nat, sN_split,
    sN_congr_lt _ (fun _ => 1) i' (fun j hj => (delta1 (i + j + 2) (k + 1)).1 (by
      rw [← h]; show i + j + 1 + 1 ≤ i + i' + 1; exact Nat.succ_le_succ (Nat.add_le_add_left hj i))),
    sN_const, sN_zero _ (i + 1) (fun j _ => (delta1 (i + (i' + j) + 2) (k + 1)).2 (by
      rw [← h]; show i + i' + 2 ≤ i + (i' + j) + 2; exact Nat.le.intro (k := j) (by lib_nat))), Nat.mul_one]
  exact Nat.add_zero _

theorem sum_id : ∀ M, sN (fun i => i) M = C M 2
  | 0 => rfl
  | M + 1 => by show sN (fun i => i) M + M = C M 1 + C M 2; rw [sum_id M, LibBinomRem.C_one]; exact Nat.add_comm _ _

/-- **All corner terms.** -/
theorem corners (k : Nat) : sN (fun i => sN (fun j => sN (dl (i + j + 2)) (k + 2)) (k + 1)) (k + 1) = C (k + 1) 2 := by
  have e := sN_rel (fun i => i) (k + 1) (fun _ => 0) (fun i => sN (fun j => sN (dl (i + j + 2)) (k + 2)) (k + 1))
    (fun n i h => by rw [Nat.zero_add, corner k n i (Nat.succ.inj h)])
  rw [← e, sN_zero (fun _ => 0) (k + 1) (fun _ _ => rfl), Nat.zero_add, sum_id]

/-- Sum of all level-k fusion coefficients. -/
def Th (k : Nat) : Nat := sN (fun i => sN (fun j => sN (fun n => fus k i j n) (k + 1)) (k + 1)) (k + 1)

theorem row_unit (k i : Nat) (hi : i ≤ k) : sN (fun n => fus k i 0 n) (k + 1) = 1 := by
  rw [sN_congr_lt _ (dl i) (k + 1) (fun n hn => fus_unit k i n hi (Nat.le_of_lt_succ hn))]
  exact (delta1 i k).1 hi

theorem row_zero (k : Nat) : sN (fun j => sN (fun n => fus k 0 j n) (k + 1)) (k + 1) = k + 1 := by
  rw [sN_congr_lt _ (fun _ => 1) (k + 1) (fun j hj => by
    rw [sN_congr _ (fun n => fus k j 0 n) (fun n => fus_comm k 0 j n)]; exact row_unit k j (Nat.le_of_lt_succ hj)),
    sN_const, Nat.mul_one]

/-- **One fixed row i + 1 at level k + 1.** -/
theorem row_succ (k i : Nat) (hi : i ≤ k) :
    sN (fun j => sN (fun n => fus (k + 1) (i + 1) j n) (k + 1 + 1)) (k + 1 + 1)
      = 1 + (sN (fun j => sN (fun n => fus k i j n) (k + 1)) (k + 1) + sN (fun j => sN (dl (i + j + 2)) (k + 2)) (k + 1)) := by
  rw [sN_front, row_unit (k + 1) (i + 1) (Nat.succ_le_succ hi), ← sN_add]
  refine congrArg (1 + ·) (sN_congr _ _ (fun j => ?_) (k + 1))
  rw [sN_congr_lt _ (fun n => fus k i j n + dl (i + j + 2) n) (k + 1 + 1) (fun n hn => fus_ss k i j n (Nat.le_of_lt_succ hn)), sN_add]
  show sN (fun n => fus k i j n) (k + 1) + fus k i j (k + 1) + _ = _
  rw [fus_wall_n]; rfl

theorem Th_succ (k : Nat) : Th (k + 1) = Th k + (k + k + 3) + C (k + 1) 2 := by
  have r : Th (k + 1) = sN (fun j => sN (fun n => fus (k + 1) 0 j n) (k + 1 + 1)) (k + 1 + 1)
      + sN (fun i => sN (fun j => sN (fun n => fus (k + 1) (i + 1) j n) (k + 1 + 1)) (k + 1 + 1)) (k + 1) := sN_front _ (k + 1)
  rw [r, row_zero, sN_congr_lt _ _ (k + 1) (fun i hi => row_succ k i (Nat.le_of_lt_succ hi)),
    sN_add (fun _ => 1), sN_add, corners, sN_const, Nat.mul_one]
  show k + 1 + 1 + (k + 1 + (Th k + C (k + 1) 2)) = _
  generalize Th k = a; generalize C (k + 1) 2 = b; lib_nat

/-- **Genus 2: Σ_(i,j,n≤k) fus k i j n = C(k + 3, 3).** -/
theorem theta : ∀ k, Th k = C (k + 3) 3
  | 0 => by decide
  | k + 1 => by
    rw [Th_succ, theta k]
    show _ = C (k + 3) 2 + C (k + 3) 3
    have p : C (k + 3) 2 = C (k + 1) 0 + C (k + 1) 1 + (C (k + 1) 1 + C (k + 1) 2) := rfl
    have q : C (k + 1) 1 = k + 1 := LibBinomRem.C_one (k + 1)
    have z : C (k + 1) 0 = 1 := C_zero_right (k + 1)
    rw [p, q, z]
    generalize C (k + 1) 2 = a; generalize C (k + 3) 3 = b; lib_nat

end LibSU2LevelGenus

#print axioms LibSU2LevelGenus.delta1
#print axioms LibSU2LevelGenus.fus_ss
#print axioms LibSU2LevelGenus.corner
#print axioms LibSU2LevelGenus.sum_id
#print axioms LibSU2LevelGenus.corners
#print axioms LibSU2LevelGenus.row_unit
#print axioms LibSU2LevelGenus.row_zero
#print axioms LibSU2LevelGenus.row_succ
#print axioms LibSU2LevelGenus.Th_succ
#print axioms LibSU2LevelGenus.theta
