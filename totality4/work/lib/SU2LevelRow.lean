/-
  lib/SU2LevelRow.lean — T46 shared library: row sums and traces of the level-k fusion matrices of SU(2)
  (lib/SU2LevelCG), for every k.
    rw_          rw_ k i j = Σ_(n≤k) fus k i j n, the number of channels of chi_i chi_j
    row_comm, row_refl   rw_ k i j = rw_ k j i;  i + i' = k  ->  rw_ k i j = rw_ k i' j
    row_low      i ≤ j, i + j ≤ k  ->  rw_ k i j = i + 1
    tr_          tr_ k j = Σ_(i≤k) fus k i j i
    tr_odd       tr_ k (2p + 1) = 0
    tr_step      2p ≤ k + 1  ->  tr_ (k+1) (2p) = tr_ k (2p) + 1
    tr_even      tr_ (2p + d) (2p) = d + 1
    row_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelGenus

namespace LibSU2LevelRow
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelFree LibSU2LevelSym LibSU2LevelCG LibSU2LevelRing
  LibSU2LevelCur LibSU2LevelGenus

/-- Number of channels of chi_i chi_j at level k. -/
def rw_ (k i j : Nat) : Nat := sN (fun n => fus k i j n) (k + 1)

theorem row_comm (k i j : Nat) : rw_ k i j = rw_ k j i := sN_congr _ _ (fun n => fus_comm k i j n) _

/-- **Reflection i -> k − i.** -/
theorem row_refl (k i i' j : Nat) (hi : i + i' = k) (hj : j ≤ k) : rw_ k i j = rw_ k i' j := by
  have e := sN_rel (fun n => fus k i' j n) (k + 1) (fun _ => 0) (fun n => fus k i j n) (fun n n' h => by
    rw [Nat.zero_add, fus_current k i i' j n n' hi hj (Nat.succ.inj h)])
  unfold rw_
  rw [← e, sN_zero (fun _ => 0) (k + 1) (fun _ _ => rfl), Nat.zero_add]

/-- **Below the truncation the number of channels is min(i, j) + 1.** -/
theorem row_low : ∀ i j k, i ≤ j → i + j ≤ k → rw_ k i j = i + 1
  | 0, j, k, _, h => by
    rw [row_comm]
    exact row_unit k j (by rw [Nat.zero_add] at h; exact h)
  | i + 1, 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | i + 1, j + 1, 0, _, h => absurd h (by rw [ss]; exact Nat.not_succ_le_zero _)
  | i + 1, j + 1, k + 1, hij, h => by
    rw [ss] at h
    have h1 : i + j + 1 ≤ k := Nat.le_of_succ_le_succ h
    have ih := row_low i j k (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le h1)
    have s : rw_ (k + 1) (i + 1) (j + 1) = rw_ k i j + sN (dl (i + j + 2)) (k + 1 + 1) := by
      unfold rw_
      rw [sN_congr_lt _ (fun n => fus k i j n + dl (i + j + 2) n) (k + 1 + 1) (fun n hn => fus_ss k i j n (Nat.le_of_lt_succ hn)), sN_add]
      show sN (fun n => fus k i j n) (k + 1) + fus k i j (k + 1) + _ = _
      rw [fus_wall_n]; rfl
    rw [s, ih, (delta1 (i + j + 2) (k + 1)).1 h]

/-- Trace of fusion with chi_j at level k (one marked point on the torus). -/
def tr_ (k j : Nat) : Nat := sN (fun i => fus k i j i) (k + 1)

theorem tr_odd (k p : Nat) : tr_ k (p + p + 1) = 0 :=
  sN_zero _ _ (fun i _ => fus_of_zero k i (p + p + 1) i (cg_odd i _ i (i + p) (by lib_nat)))

theorem dl_dbl : ∀ i p, dl (i + i) (p + p) = dl i p
  | 0, 0 => rfl
  | 0, p + 1 => by rw [show p + 1 + (p + 1) = (p + p + 1) + 1 by lib_nat]; rfl
  | i + 1, 0 => by rw [show i + 1 + (i + 1) = (i + i + 1) + 1 by lib_nat]; rfl
  | i + 1, p + 1 => by
    rw [show p + 1 + (p + 1) = (p + p) + 1 + 1 by lib_nat, show i + 1 + (i + 1) = (i + i) + 1 + 1 by lib_nat]
    show dl (i + i) (p + p) = dl i p
    exact dl_dbl i p

/-- **One more level adds one to every even trace.** -/
theorem tr_step (k p : Nat) (h : p + p ≤ k + 1) : tr_ (k + 1) (p + p) = tr_ k (p + p) + 1 := by
  have a : tr_ (k + 1) (p + p) = sN (fun i => fus (k + 1) i i (p + p)) (k + 1 + 1) :=
    sN_congr _ _ (fun i => fus_swap (k + 1) i (p + p) i) _
  have b : tr_ k (p + p) = sN (fun i => fus k i i (p + p)) (k + 1) := sN_congr _ _ (fun i => fus_swap k i (p + p) i) _
  have d : sN (fun i => dl i p) (k + 1 + 1) = 1 := by
    rw [sN_congr _ (dl p) (fun i => LibSU2PathSym.dl_symm i p)]
    exact (delta1 p (k + 1)).1 (Nat.le_trans (Nat.le_add_right p p) h)
  rw [sN_front] at d
  rw [a, b, sN_front, sN_congr (fun i => fus (k + 1) (i + 1) (i + 1) (p + p)) (fun i => fus k i i (p + p) + dl (i + 1) p)
    (fun i => by rw [fus_ss k i i (p + p) h, show i + i + 2 = i + 1 + (i + 1) by lib_nat, dl_dbl]), sN_add,
    fus_unit (k + 1) 0 (p + p) (Nat.zero_le _) h, show dl 0 (p + p) = dl 0 p from dl_dbl 0 p]
  refine Eq.trans ?_ (congrArg (sN (fun i => fus k i i (p + p)) (k + 1) + ·) d)
  generalize dl 0 p = x; generalize sN (fun i => fus k i i (p + p)) (k + 1) = y
  generalize sN (fun i => dl (i + 1) p) (k + 1) = z
  show x + (y + z) = y + (x + z)
  lib_nat

/-- **Trace of fusion with an even character: tr_ (2p + d) (2p) = d + 1.** -/
theorem tr_even (p : Nat) : ∀ d, tr_ (p + p + d) (p + p) = d + 1
  | 0 => by
    match p with
    | 0 => rfl
    | q + 1 =>
      rw [show q + 1 + (q + 1) + 0 = (q + q + 1) + 1 by lib_nat, tr_step (q + q + 1) (q + 1) (Nat.le_of_eq (by lib_nat))]
      refine congrArg (· + 1) (sN_zero _ _ (fun i _ => ?_))
      show fus (q + q + 1) i (q + 1 + (q + 1)) i = 0
      rw [show q + 1 + (q + 1) = (q + q + 1) + 1 by lib_nat]; exact fus_wall_j _ i i
  | d + 1 => by
    show tr_ (p + p + d + 1) (p + p) = d + 1 + 1
    rw [tr_step (p + p + d) p (Nat.le_succ_of_le (Nat.le_add_right _ _)), tr_even p d]

/-- **Spot checks.** -/
theorem row_check : rw_ 4 1 2 = 2 ∧ rw_ 4 2 2 = 3 ∧ rw_ 4 3 2 = 2 ∧ rw_ 4 4 3 = 1 ∧ tr_ 4 2 = 3 ∧ tr_ 4 3 = 0 ∧ tr_ 5 4 = 2 := by decide

end LibSU2LevelRow

#print axioms LibSU2LevelRow.row_comm
#print axioms LibSU2LevelRow.row_refl
#print axioms LibSU2LevelRow.row_low
#print axioms LibSU2LevelRow.tr_odd
#print axioms LibSU2LevelRow.dl_dbl
#print axioms LibSU2LevelRow.tr_step
#print axioms LibSU2LevelRow.tr_even
#print axioms LibSU2LevelRow.row_check
