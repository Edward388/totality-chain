/-
  lib/SU2LevelHandle.lean — T46 shared library: the handle matrix of the SU(2) level-k fusion ring and the counts for
  closed surfaces of every genus, in natural numbers.
    cg_01, fus_sq    the fusion coefficients are 0 or 1, so fus * fus = fus
    Mu k f i n       Σ_(a≤k) f a fus k i a n, the matrix of multiplication by Σ f(a) chi_a
    Mu_comp          the product of two such matrices is such a matrix
    Hd k i n         Σ_(j≤k) F4 k i j j n, the handle matrix;  Hd_mu: Hd = Mu (tr_ k);  Hd_vac: Hd k 0 n = tr_ k n
    Hp k g           the g-th power of Hd;  Hp_add, Hp_mu
    Zg k g           Hp k g 0 0, the count for the closed surface of genus g
    Zg_trace         Σ_(i≤k) Hp k g i i = Zg k (g + 1)
    genus_one, genus_two    Zg k 1 = k + 1,  Zg k 2 = C(k + 3, 3);  tr_sq: Σ_(a≤k) tr_ k a ^ 2 = C(k + 3, 3)
    handle_check     Zg 1 3 = 8, Zg 2 3 = 36
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelChain

namespace LibSU2LevelHandle
open LibBinom LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur
  LibSU2LevelGenus LibSU2LevelRow LibSU2LevelChain

theorem dl_01 (a b : Nat) : dl a b = 0 ∨ dl a b = 1 := by
  unfold dl
  cases Nat.beq a b with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

/-- **The Clebsch-Gordan numbers are 0 or 1.** -/
theorem cg_01 : ∀ i j n, cg i j n = 0 ∨ cg i j n = 1
  | i, 0, n => by rw [cg_0]; exact dl_01 i n
  | 0, j + 1, n => by rw [cg_comm, cg_0]; exact dl_01 (j + 1) n
  | i + 1, j + 1, n => by
    rw [cg_s]
    match Nat.lt_or_ge (i + j) n with
    | Or.inl h => rw [cg_far_n i j n h, Nat.zero_add]; exact dl_01 _ _
    | Or.inr h => rw [dl_gt (i + j + 2) n (Nat.lt_of_le_of_lt h (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))]; exact cg_01 i j n

theorem fus_sq (k i j n : Nat) : fus k i j n * fus k i j n = fus k i j n := by
  match Nat.lt_or_ge (k + k) (i + j + n) with
  | Or.inl h => rw [fus_out k i j n h]
  | Or.inr h =>
    rw [fus_in k i j n h]
    match cg_01 i j n with
    | Or.inl e => rw [e]
    | Or.inr e => rw [e]

theorem fus_rev (k i j n : Nat) : fus k i j n = fus k n j i := by
  rw [fus_comm k i j n, fus_swap k j i n, fus_comm k j n i]

/-- Multiplication by the combination Σ_(a≤k) f a chi_a. -/
def Mu (k : Nat) (f : Nat → Nat) (i n : Nat) : Nat := sN (fun a => f a * fus k i a n) (k + 1)

/-- **The product of two multiplication matrices.** -/
theorem Mu_comp (k : Nat) (f g : Nat → Nat) (i n : Nat) (hi : i ≤ k) (hn : n ≤ k) :
    sN (fun m => Mu k f i m * Mu k g m n) (k + 1) = Mu k (fun l => sN (fun a => f a * Mu k g a l) (k + 1)) i n := by
  have inner : ∀ a, a < k + 1 → sN (fun m => fus k i a m * Mu k g m n) (k + 1) = sN (fun l => Mu k g a l * fus k i l n) (k + 1) := by
    intro a ha
    have l1 : sN (fun m => fus k i a m * Mu k g m n) (k + 1)
        = sN (fun b => sN (fun m => fus k i a m * fus k m b n) (k + 1) * g b) (k + 1) := by
      rw [← sN_assoc (fus k i a) (fun m b => fus k m b n) g (k + 1)]
      exact sN_congr _ _ (fun m => congrArg (fus k i a m * ·) (sN_congr _ _ (fun b => Nat.mul_comm _ _) _)) _
    have l2 : sN (fun l => Mu k g a l * fus k i l n) (k + 1)
        = sN (fun b => g b * sN (fun l => fus k a b l * fus k i l n) (k + 1)) (k + 1) :=
      (sN_assoc g (fun b l => fus k a b l) (fun l => fus k i l n) (k + 1)).symm
    rw [l1, l2]
    exact sN_congr_lt _ _ _ (fun b hb => by
      rw [fus_assoc k i a b n hi (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb) hn, Nat.mul_comm])
  have r1 : sN (fun m => Mu k f i m * Mu k g m n) (k + 1)
      = sN (fun a => f a * sN (fun m => fus k i a m * Mu k g m n) (k + 1)) (k + 1) :=
    (sN_assoc f (fun a m => fus k i a m) (fun m => Mu k g m n) (k + 1)).symm
  have r2 : Mu k (fun l => sN (fun a => f a * Mu k g a l) (k + 1)) i n
      = sN (fun a => f a * sN (fun l => Mu k g a l * fus k i l n) (k + 1)) (k + 1) :=
    (sN_assoc f (fun a l => Mu k g a l) (fun l => fus k i l n) (k + 1)).symm
  rw [r1, r2]
  exact sN_congr_lt _ _ _ (fun a ha => by rw [inner a ha])

/-- **Trace of a multiplication matrix.** -/
theorem Mu_trace (k : Nat) (f : Nat → Nat) : sN (fun i => Mu k f i i) (k + 1) = sN (fun a => f a * tr_ k a) (k + 1) := by
  unfold Mu
  rw [sN_swap (fun i a => f a * fus k i a i) (k + 1) (k + 1)]
  exact sN_congr _ _ (fun a => sN_mul_l (f a) (fun i => fus k i a i) _) _

/-- **The vacuum row of a multiplication matrix.** -/
theorem Mu_vac (k : Nat) (f : Nat → Nat) (n : Nat) (hn : n ≤ k) : Mu k f 0 n = f n := by
  unfold Mu
  rw [sN_congr_lt _ (fun a => f a * dl a n) (k + 1) (fun a ha => by
    rw [fus_comm k 0 a n, fus_unit k a n (Nat.le_of_lt_succ ha) hn])]
  exact (sum_delta f n k).1 hn

/-- The handle matrix. -/
def Hd (k i n : Nat) : Nat := sN (fun j => F4 k i j j n) (k + 1)

/-- **The handle is multiplication by Σ_a tr_ k a chi_a.** -/
theorem Hd_mu (k i n : Nat) (hi : i ≤ k) (hn : n ≤ k) : Hd k i n = Mu k (tr_ k) i n := by
  unfold Hd
  rw [sN_congr_lt (fun j => F4 k i j j n) (fun j => sN (fun l => fus k j j l * fus k i l n) (k + 1)) (k + 1) (fun j hj =>
    fus_assoc k i j j n hi (Nat.le_of_lt_succ hj) (Nat.le_of_lt_succ hj) hn),
    sN_swap (fun j l => fus k j j l * fus k i l n) (k + 1) (k + 1)]
  refine sN_congr _ _ (fun l => ?_) (k + 1)
  show _ = sN (fun j => fus k j l j) (k + 1) * fus k i l n
  rw [Nat.mul_comm (sN (fun j => fus k j l j) (k + 1)), ← sN_mul_l]
  exact sN_congr _ _ (fun j => by rw [fus_swap k j j l, Nat.mul_comm]) _

theorem Hd_symm (k i n : Nat) (hi : i ≤ k) (hn : n ≤ k) : Hd k i n = Hd k n i := by
  rw [Hd_mu k i n hi hn, Hd_mu k n i hn hi]
  exact sN_congr _ _ (fun a => by rw [fus_rev k i a n]) _

theorem Hd_vac (k n : Nat) (hn : n ≤ k) : Hd k 0 n = tr_ k n := by
  rw [Hd_mu k 0 n (Nat.zero_le k) hn, Mu_vac k (tr_ k) n hn]

/-- Powers of the handle matrix. -/
def Hp (k : Nat) : Nat → Nat → Nat → Nat
  | 0 => dl
  | g + 1 => fun i n => sN (fun m => Hd k i m * Hp k g m n) (k + 1)

theorem Hp_one (k i n : Nat) (hn : n ≤ k) : Hp k 1 i n = Hd k i n := (sum_delta (Hd k i) n k).1 hn

/-- **Gluing two surfaces along a circle.** -/
theorem Hp_add (k b n : Nat) : ∀ a i, i ≤ k → Hp k (a + b) i n = sN (fun m => Hp k a i m * Hp k b m n) (k + 1)
  | 0, i, hi => by
    show Hp k (0 + b) i n = sN (fun m => dl i m * Hp k b m n) (k + 1)
    rw [Nat.zero_add, sN_congr _ (fun m => Hp k b m n * dl m i) (fun m => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm])]
    exact ((sum_delta (fun m => Hp k b m n) i k).1 hi).symm
  | a + 1, i, _ => by
    rw [Nat.succ_add]
    show sN (fun m => Hd k i m * Hp k (a + b) m n) (k + 1) = sN (fun m => sN (fun l => Hd k i l * Hp k a l m) (k + 1) * Hp k b m n) (k + 1)
    rw [← sN_assoc (Hd k i) (Hp k a) (fun m => Hp k b m n) (k + 1)]
    exact sN_congr_lt _ _ _ (fun m hm => by rw [Hp_add k b n a m (Nat.le_of_lt_succ hm)])

/-- **Every power is multiplication by its vacuum row.** -/
theorem Hp_mu (k : Nat) : ∀ g i n, i ≤ k → n ≤ k → Hp k g i n = Mu k (Hp k g 0) i n
  | 0, i, n, hi, hn => by
    show dl i n = sN (fun a => dl 0 a * fus k i a n) (k + 1)
    rw [sN_congr _ (fun a => fus k i a n * dl a 0) (fun a => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm]),
      (sum_delta (fun a => fus k i a n) 0 k).1 (Nat.zero_le k), fus_unit k i n hi hn]
  | g + 1, i, n, hi, hn => by
    have l : Hp k (g + 1) i n = sN (fun m => Mu k (tr_ k) i m * Mu k (Hp k g 0) m n) (k + 1) :=
      sN_congr_lt _ _ _ (fun m hm => by
        rw [Hd_mu k i m hi (Nat.le_of_lt_succ hm), Hp_mu k g m n (Nat.le_of_lt_succ hm) hn])
    rw [l, Mu_comp k (tr_ k) (Hp k g 0) i n hi hn]
    refine sN_congr_lt _ _ _ (fun a ha => congrArg (· * fus k i a n) ?_)
    show sN (fun b => tr_ k b * Mu k (Hp k g 0) b a) (k + 1) = sN (fun m => Hd k 0 m * Hp k g m a) (k + 1)
    exact sN_congr_lt _ _ _ (fun b hb => by
      rw [Hd_vac k b (Nat.le_of_lt_succ hb), Hp_mu k g b a (Nat.le_of_lt_succ hb) (Nat.le_of_lt_succ ha)])

/-- Count for the closed surface of genus g at level k. -/
def Zg (k g : Nat) : Nat := Hp k g 0 0

/-- **Closing a surface with two boundary circles adds one to the genus.** -/
theorem Zg_trace (k g : Nat) : sN (fun i => Hp k g i i) (k + 1) = Zg k (g + 1) := by
  unfold Zg
  rw [sN_congr_lt _ (fun i => Mu k (Hp k g 0) i i) (k + 1) (fun i hi =>
    Hp_mu k g i i (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hi)), Mu_trace, Hp_add k 1 0 g 0 (Nat.zero_le k)]
  exact sN_congr_lt _ _ _ (fun a ha => by
    rw [Hp_one k a 0 (Nat.zero_le k), Hd_symm k a 0 (Nat.le_of_lt_succ ha) (Nat.zero_le k), Hd_vac k a (Nat.le_of_lt_succ ha)])

/-- **Genus 1: the number of labels.** -/
theorem genus_one (k : Nat) : Zg k 1 = k + 1 := by
  rw [← Zg_trace k 0, sN_congr (fun i => Hp k 0 i i) (fun _ => 1) (fun i => dl_self i), LibSU2LevelCount.sN_const, Nat.mul_one]

/-- The trace of the handle matrix is the sum of all fusion coefficients. -/
theorem Hd_trace (k : Nat) : sN (fun i => Hd k i i) (k + 1) = Th k :=
  sN_congr _ _ (fun i => sN_congr _ _ (fun j => sN_congr _ _ (fun l => by
    rw [← fus_rev k i j l, fus_sq]) _) _) _

/-- **Genus 2: C(k + 3, 3).** -/
theorem genus_two (k : Nat) : Zg k 2 = C (k + 3) 3 := by
  rw [← Zg_trace k 1, sN_congr_lt _ (fun i => Hd k i i) (k + 1) (fun i hi => Hp_one k i i (Nat.le_of_lt_succ hi)), Hd_trace, theta]

/-- **The same count from two tori with one boundary circle each.** -/
theorem tr_sq (k : Nat) : sN (fun a => tr_ k a * tr_ k a) (k + 1) = C (k + 3) 3 := by
  rw [← Mu_trace k (tr_ k), ← theta k, ← Hd_trace k]
  exact sN_congr_lt _ _ _ (fun i hi => (Hd_mu k i i (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hi)).symm)

/-- **Spot checks in genus 3.** -/
theorem handle_check : Zg 1 3 = 8 ∧ Zg 2 3 = 36 := by decide

end LibSU2LevelHandle

#print axioms LibSU2LevelHandle.dl_01
#print axioms LibSU2LevelHandle.cg_01
#print axioms LibSU2LevelHandle.fus_sq
#print axioms LibSU2LevelHandle.fus_rev
#print axioms LibSU2LevelHandle.Mu_comp
#print axioms LibSU2LevelHandle.Mu_trace
#print axioms LibSU2LevelHandle.Mu_vac
#print axioms LibSU2LevelHandle.Hd_mu
#print axioms LibSU2LevelHandle.Hd_symm
#print axioms LibSU2LevelHandle.Hd_vac
#print axioms LibSU2LevelHandle.Hp_one
#print axioms LibSU2LevelHandle.Hp_add
#print axioms LibSU2LevelHandle.Hp_mu
#print axioms LibSU2LevelHandle.Zg_trace
#print axioms LibSU2LevelHandle.genus_one
#print axioms LibSU2LevelHandle.Hd_trace
#print axioms LibSU2LevelHandle.genus_two
#print axioms LibSU2LevelHandle.tr_sq
#print axioms LibSU2LevelHandle.handle_check
