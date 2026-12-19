/-
  lib/SU2LevelMono.lean — T46 shared library: monotonicity in the level and in the genus of the SU(2) level k counts
  (lib/SU2LevelSurf, lib/SU2LevelConv).
    sN_grow        f ≤ g pointwise  ->  sN f M ≤ sN g (M + 1);   sN_head   f 0 ≤ sN f (M + 1)
    fus_mono, Ch_mono, Hd_mono, Hp_mono    each entry at level k is at most the entry at level k + 1
    Sf_mono, Zg_mono    Zg k g ≤ Zg (k + 1) g;   Zg_mono_le   the same for k ≤ l
    super          Zg k g * Zg k h ≤ Zg k (g + h)
    genus_mono     Zg k g ≤ Zg k (g + h)
    mono_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSurf
import lib.SU2LevelConv

namespace LibSU2LevelMono
open LibSU2WalkImages LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur LibSU2LevelChain LibSU2LevelHandle
  LibSU2LevelSurf LibSU2LevelUpper LibSU2LevelConv

theorem sN_grow (f g : Nat → Nat) (h : ∀ n, f n ≤ g n) (M : Nat) : sN f M ≤ sN g (M + 1) :=
  Nat.le_trans (sN_le_lt f g M (fun n _ => h n)) (Nat.le_add_right _ _)

theorem sN_head (f : Nat → Nat) : ∀ M, f 0 ≤ sN f (M + 1)
  | 0 => Nat.le_add_left _ _
  | M + 1 => Nat.le_trans (sN_head f M) (Nat.le_add_right _ _)

/-- **A fusion coefficient does not decrease when the level grows.** -/
theorem fus_mono (k i j n : Nat) : fus k i j n ≤ fus (k + 1) i j n := by
  match Nat.lt_or_ge (k + k) (i + j + n) with
  | Or.inl h => rw [fus_out k i j n h]; exact Nat.zero_le _
  | Or.inr h =>
    rw [fus_in k i j n h, fus_in (k + 1) i j n (Nat.le_trans h (by lib_natb_le))]; exact Nat.le_refl _

theorem Ch_mono (k : Nat) : ∀ l i n, Ch k l i n ≤ Ch (k + 1) l i n
  | [], _, _ => Nat.le_refl _
  | a :: l, i, n => sN_grow _ _ (fun m => Nat.mul_le_mul (fus_mono k i a m) (Ch_mono k l m n)) (k + 1)

theorem Hd_mono (k i n : Nat) : Hd k i n ≤ Hd (k + 1) i n :=
  sN_grow _ _ (fun j => sN_grow _ _ (fun l => Nat.mul_le_mul (fus_mono k i j l) (fus_mono k l j n)) (k + 1)) (k + 1)

theorem Hp_mono (k : Nat) : ∀ g i n, Hp k g i n ≤ Hp (k + 1) g i n
  | 0, _, _ => Nat.le_refl _
  | g + 1, i, n => sN_grow _ _ (fun m => Nat.mul_le_mul (Hd_mono k i m) (Hp_mono k g m n)) (k + 1)

/-- **Level monotonicity, genus g with marked points.** -/
theorem Sf_mono (k g : Nat) (l : List Nat) (n : Nat) : Sf k g l n ≤ Sf (k + 1) g l n :=
  sN_grow _ _ (fun m => Nat.mul_le_mul (Hp_mono k g 0 m) (Ch_mono k l m n)) (k + 1)

theorem Zg_mono (k g : Nat) : Zg k g ≤ Zg (k + 1) g := Hp_mono k g 0 0

/-- **Level monotonicity for closed surfaces.** -/
theorem Zg_mono_le (k g : Nat) : ∀ d, Zg k g ≤ Zg (k + d) g
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (Zg_mono_le k g d) (Zg_mono (k + d) g)

/-- **Connected sums: the vacuum term of the cut.** -/
theorem super (k g h : Nat) : Zg k g * Zg k h ≤ Zg k (g + h) := by
  rw [glue k g h]; exact sN_head (fun m => Hp k g 0 m * Hp k h 0 m) k

theorem genus_mono (k g h : Nat) : Zg k g ≤ Zg k (g + h) :=
  Nat.le_trans (by have := Nat.mul_le_mul_left (Zg k g) (ratio_pos k h).2; rw [Nat.mul_one] at this; exact this) (super k g h)

/-- **Spot checks.** -/
theorem mono_check : Zg 1 3 = 8 ∧ Zg 2 3 = 36 ∧ Zg 3 3 = 120 ∧ Zg 2 1 * Zg 2 2 = 30 ∧ Sf 1 1 [1, 1] 0 = 2 ∧ Sf 2 1 [1, 1] 0 = 4 := by decide

end LibSU2LevelMono

#print axioms LibSU2LevelMono.sN_grow
#print axioms LibSU2LevelMono.sN_head
#print axioms LibSU2LevelMono.fus_mono
#print axioms LibSU2LevelMono.Ch_mono
#print axioms LibSU2LevelMono.Hd_mono
#print axioms LibSU2LevelMono.Hp_mono
#print axioms LibSU2LevelMono.Sf_mono
#print axioms LibSU2LevelMono.Zg_mono
#print axioms LibSU2LevelMono.Zg_mono_le
#print axioms LibSU2LevelMono.super
#print axioms LibSU2LevelMono.genus_mono
#print axioms LibSU2LevelMono.mono_check
