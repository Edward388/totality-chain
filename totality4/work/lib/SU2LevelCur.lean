/-
  lib/SU2LevelCur.lean — T46 shared library: the simple current chi_k and four-point numbers of the level-k fusion
  ring fus k i j n (lib/SU2LevelCG, lib/SU2LevelRing).
    gs_refl       the neighbour sum commutes with n -> k − n on functions vanishing at k + 1
    fus_current   i + i' = k, n + n' = k, j ≤ k  ->  fus k i j n = fus k i' j n'
    fus_top       j, n ≤ k, n + n' = k  ->  fus k k j n = [j = n']          (chi_k chi_j = chi_(k−j))
    F4            Σ_(l≤k) fus k i j l fus k l h n
    F4_12, F4_34, F4_23    invariance under exchanging i, j; h, n; j, h
    fus_commute   the matrices of fusion with chi_a and chi_b commute
    cur_check     Σ_(i,j,n≤k) fus k i j n = 4, 10, 20 for k = 1, 2, 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelRing

namespace LibSU2LevelCur
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelRefl LibSU2LevelMoments LibSU2LevelSym
  LibSU2LevelCG LibSU2LevelRing

/-- **Reflection n -> k − n and the neighbour sum.** -/
theorem gs_refl (k : Nat) (f g : Nat → Nat) (hf : f (k + 1) = 0) (hg : g (k + 1) = 0)
    (h : ∀ n n', n + n' = k → f n = g n') : ∀ n n', n + n' = k → gs f n = gs g n'
  | 0, 0, e => by
    have e' : k = 0 := e.symm
    show f 1 = g 1
    rw [e'] at hf hg
    exact hf.trans hg.symm
  | 0, p + 1, e => by
    have e' : k = p + 1 := e.symm.trans (Nat.zero_add _)
    show f 1 = g p + g (p + 2)
    rw [e'] at hg
    rw [hg, h 1 p (by rw [e']; lib_nat)]; rfl
  | q + 1, 0, e => by
    have e' : k = q + 1 := e.symm
    show f q + f (q + 2) = g 1
    rw [e'] at hf
    rw [hf, h q 1 e'.symm]; rfl
  | q + 1, p + 1, e => by
    show f q + f (q + 2) = g p + g (p + 2)
    rw [h q (p + 2) (by rw [← e]; lib_nat), h (q + 2) p (by rw [← e]; lib_nat)]; exact Nat.add_comm _ _

/-- **The simple current: fus k i j n = fus k (k−i) j (k−n).** -/
theorem fus_current' (k i i' : Nat) (hi : i + i' = k) : ∀ j, j ≤ k →
    (∀ n n', n + n' = k → fus k i j n = fus k i' j n') ∧ (∀ n n', n + n' = k → fus k i (j + 1) n = fus k i' (j + 1) n')
  | 0, _ => by
    have z : ∀ n n', n + n' = k → fus k i 0 n = fus k i' 0 n' := fun n n' h => by
      rw [fus_unit k i n (le_of_sum hi) (le_of_sum h), fus_unit k i' n' (le_of_sum' hi) (le_of_sum' h)]
      exact dl_refl i i' n n' (hi.trans h.symm)
    refine ⟨z, fun n n' h => ?_⟩
    have a : fus k i 1 n = gs (fus k i 0) n := fus_wave k i (le_of_sum hi) 0 n (Nat.zero_le k) (le_of_sum h)
    have b : fus k i' 1 n' = gs (fus k i' 0) n' := fus_wave k i' (le_of_sum' hi) 0 n' (Nat.zero_le k) (le_of_sum' h)
    rw [a, b]; exact gs_refl k _ _ (fus_wall_n k i 0) (fus_wall_n k i' 0) z n n' h
  | j + 1, hj => by
    have ih := fus_current' k i i' hi j (Nat.le_of_succ_le hj)
    refine ⟨ih.2, fun n n' h => ?_⟩
    have a : fus k i j n + fus k i (j + 2) n = gs (fus k i (j + 1)) n := fus_wave k i (le_of_sum hi) (j + 1) n hj (le_of_sum h)
    have b : fus k i' j n' + fus k i' (j + 2) n' = gs (fus k i' (j + 1)) n' :=
      fus_wave k i' (le_of_sum' hi) (j + 1) n' hj (le_of_sum' h)
    have c := gs_refl k _ _ (fus_wall_n k i (j + 1)) (fus_wall_n k i' (j + 1)) ih.2 n n' h
    rw [ih.1 n n' h] at a
    exact add_cancel_l (fus k i' j n') _ _ (a.trans (c.trans b.symm))

theorem fus_current (k i i' j n n' : Nat) (hi : i + i' = k) (hj : j ≤ k) (hn : n + n' = k) :
    fus k i j n = fus k i' j n' := (fus_current' k i i' hi j hj).1 n n' hn

/-- **chi_k chi_j = chi_(k−j).** -/
theorem fus_top (k j n n' : Nat) (hj : j ≤ k) (hn : n + n' = k) : fus k k j n = dl j n' := by
  rw [fus_current k k 0 j n n' (Nat.add_zero k) hj hn, fus_comm, fus_unit k j n' hj (le_of_sum' hn)]

/-- Four-point number: multiplicity of chi_n in chi_i chi_j chi_h. -/
def F4 (k i j h n : Nat) : Nat := sN (fun l => fus k i j l * fus k l h n) (k + 1)

theorem F4_12 (k i j h n : Nat) : F4 k i j h n = F4 k j i h n :=
  sN_congr _ _ (fun l => by rw [fus_comm k i j l]) (k + 1)

theorem F4_34 (k i j h n : Nat) : F4 k i j h n = F4 k i j n h :=
  sN_congr _ _ (fun l => by rw [fus_swap k l h n]) (k + 1)

/-- **Crossing: j and h may be exchanged.** -/
theorem F4_23 (k i j h n : Nat) (hi : i ≤ k) (hj : j ≤ k) (hh : h ≤ k) (hn : n ≤ k) : F4 k i j h n = F4 k i h j n := by
  unfold F4
  rw [fus_assoc k i j h n hi hj hh hn, fus_assoc k i h j n hi hh hj hn]
  exact sN_congr _ _ (fun l => by rw [fus_comm k j h l]) (k + 1)

/-- **Fusion with chi_a commutes with fusion with chi_b.** -/
theorem fus_commute (k a b i n : Nat) (ha : a ≤ k) (hb : b ≤ k) (hi : i ≤ k) (hn : n ≤ k) :
    sN (fun l => fus k a i l * fus k b l n) (k + 1) = sN (fun l => fus k b i l * fus k a l n) (k + 1) := by
  have e : ∀ x y, sN (fun l => fus k x i l * fus k y l n) (k + 1) = F4 k i x y n := fun x y =>
    sN_congr _ _ (fun l => by rw [fus_comm k x i l, fus_comm k y l n]) (k + 1)
  rw [e a b, e b a]; exact F4_23 k i a b n hi ha hb hn

/-- **Sum of all level-k fusion coefficients for k = 1, 2, 3: 4, 10, 20.** -/
theorem cur_check : sN (fun i => sN (fun j => sN (fun n => fus 1 i j n) 2) 2) 2 = 4 ∧
    sN (fun i => sN (fun j => sN (fun n => fus 2 i j n) 3) 3) 3 = 10 ∧
    sN (fun i => sN (fun j => sN (fun n => fus 3 i j n) 4) 4) 4 = 20 := by decide

end LibSU2LevelCur

#print axioms LibSU2LevelCur.gs_refl
#print axioms LibSU2LevelCur.fus_current'
#print axioms LibSU2LevelCur.fus_current
#print axioms LibSU2LevelCur.fus_top
#print axioms LibSU2LevelCur.F4_12
#print axioms LibSU2LevelCur.F4_34
#print axioms LibSU2LevelCur.F4_23
#print axioms LibSU2LevelCur.fus_commute
#print axioms LibSU2LevelCur.cur_check
