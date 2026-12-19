/-
  lib/SU2LevelConv.lean — T46 shared library: cutting a surface and log-convexity of the SU(2) level k genus counts
  (lib/SU2LevelHandle), with the Cauchy-Schwarz inequality for sums of natural numbers.
    cs_step        A^2 ≤ F G and c^2 ≤ a b  ->  (A + c)^2 ≤ (F + a)(G + b)
    cs             (Σ f g)^2 ≤ (Σ f^2)(Σ g^2);  cs2 the same for double sums
    Hp_symm        powers of the handle matrix are symmetric
    glue           Zg k (g + h) = Σ_(m≤k) Hp k g 0 m * Hp k h 0 m
    glue2          Zg k (g + h + 1) = Σ_(i,m≤k) Hp k g i m * Hp k h i m
    log_convex     Zg k (g + 1)^2 ≤ Zg k g * Zg k (g + 2)   for every g
    ratio          (k + 1) Zg k g ≤ Zg k (g + 1);   pow_le   (k + 1)^g ≤ Zg k g
    conv_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelUpper
import lib.SU2LevelLow
import lib.NatBigLe

namespace LibSU2LevelConv
open LibSU2WalkImages LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelHandle LibSU2LevelUpper LibSU2LevelLow

theorem sq_le (x y : Nat) (h : x * x ≤ y * y) : x ≤ y := by
  match Nat.lt_or_ge y x with
  | Or.inr h1 => exact h1
  | Or.inl h1 =>
    match Nat.le.dest h1 with
    | ⟨d, e⟩ =>
      rw [← e] at h
      exact absurd (Nat.le_trans (show y * y + 1 ≤ (y + 1 + d) * (y + 1 + d) by lib_natb_le) h) (Nat.not_succ_le_self _)

/-- **One step of the Cauchy-Schwarz inequality.** -/
theorem cs_step (A F G a b c : Nat) (h : A * A ≤ F * G) (h1 : c * c ≤ a * b) : (A + c) * (A + c) ≤ (F + a) * (G + b) := by
  have m : 2 * (A * c) ≤ F * b + a * G := by
    apply sq_le
    have e1 : 4 * ((A * A) * (c * c)) ≤ 4 * ((F * G) * (a * b)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h h1)
    have e2 := amgm (F * b) (a * G)
    lib_natb_le [e1, e2]
  lib_natb_le [h, h1, m]

/-- **Cauchy-Schwarz for sums of natural numbers.** -/
theorem cs (f g : Nat → Nat) : ∀ N, sN (fun i => f i * g i) N * sN (fun i => f i * g i) N ≤ sN (fun i => f i * f i) N * sN (fun i => g i * g i) N
  | 0 => Nat.le_refl 0
  | N + 1 => cs_step _ _ _ _ _ _ (cs f g N) (by
    show f N * g N * (f N * g N) ≤ f N * f N * (g N * g N); lib_natb_le)

/-- **Cauchy-Schwarz for double sums.** -/
theorem cs2 (f g : Nat → Nat → Nat) (M : Nat) : ∀ N,
    sN (fun i => sN (fun m => f i m * g i m) M) N * sN (fun i => sN (fun m => f i m * g i m) M) N
      ≤ sN (fun i => sN (fun m => f i m * f i m) M) N * sN (fun i => sN (fun m => g i m * g i m) M) N
  | 0 => Nat.le_refl 0
  | N + 1 => cs_step _ _ _ _ _ _ (cs2 f g M N) (cs (f N) (g N) M)

theorem Hp_symm (k : Nat) : ∀ g i n, i ≤ k → n ≤ k → Hp k g i n = Hp k g n i
  | 0, i, n, _, _ => LibSU2PathSym.dl_symm i n
  | g + 1, i, n, hi, hn => by
    rw [Hp_add k 1 i g n hn]
    show sN (fun m => Hd k i m * Hp k g m n) (k + 1) = _
    refine sN_congr_lt _ _ (k + 1) (fun m hm => ?_)
    have h := Nat.le_of_lt_succ hm
    show Hd k i m * Hp k g m n = Hp k g n m * Hp k 1 m i
    rw [Hp_one k m i hi, Hd_symm k i m hi h, Hp_symm k g m n h hn]; exact Nat.mul_comm _ _

/-- **Cutting along one circle.** -/
theorem glue (k g h : Nat) : Zg k (g + h) = sN (fun m => Hp k g 0 m * Hp k h 0 m) (k + 1) := by
  refine (Hp_add k h 0 g 0 (Nat.zero_le k)).trans (sN_congr_lt _ _ (k + 1) (fun m hm => ?_))
  show Hp k g 0 m * Hp k h m 0 = _
  rw [Hp_symm k h m 0 (Nat.le_of_lt_succ hm) (Nat.zero_le k)]

/-- **Cutting along two circles.** -/
theorem glue2 (k g h : Nat) : Zg k (g + h + 1) = sN (fun i => sN (fun m => Hp k g i m * Hp k h i m) (k + 1)) (k + 1) := by
  rw [← Zg_trace k (g + h)]
  refine sN_congr_lt _ _ (k + 1) (fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ hi
  refine (Hp_add k h i g i hi').trans (sN_congr_lt _ _ (k + 1) (fun m hm => ?_))
  show Hp k g i m * Hp k h m i = _
  rw [Hp_symm k h m i (Nat.le_of_lt_succ hm) hi']

theorem conv_even (k g h : Nat) : Zg k (g + h) * Zg k (g + h) ≤ Zg k (g + g) * Zg k (h + h) := by
  rw [glue k g h, glue k g g, glue k h h]; exact cs _ _ _

theorem conv_odd (k g h : Nat) : Zg k (g + h + 1) * Zg k (g + h + 1) ≤ Zg k (g + g + 1) * Zg k (h + h + 1) := by
  rw [glue2 k g h, glue2 k g g, glue2 k h h]; exact cs2 _ _ _ _

/-- **Log-convexity in the genus.** -/
theorem log_convex (k g : Nat) : Zg k (g + 1) * Zg k (g + 1) ≤ Zg k g * Zg k (g + 2) := by
  match parity g with
  | Or.inl ⟨a, e⟩ =>
    have h := conv_even k a (a + 1)
    rw [show a + 1 + (a + 1) = a + a + 2 by lib_nat] at h
    rw [e]; exact h
  | Or.inr ⟨a, e⟩ =>
    have h := conv_odd k a (a + 1)
    rw [show a + 1 + (a + 1) + 1 = a + a + 1 + 2 by lib_nat] at h
    rw [e]; exact h

theorem le_of_mul (x y c : Nat) (h : x * (c + 1) ≤ y * (c + 1)) : x ≤ y := by
  match Nat.lt_or_ge y x with
  | Or.inr h1 => exact h1
  | Or.inl h1 =>
    exact absurd (Nat.le_trans (show y * (c + 1) + 1 ≤ x * (c + 1) by
      have := Nat.mul_le_mul_right (c + 1) h1; lib_natb_le [this]) h) (Nat.not_succ_le_self _)

theorem ratio_pos (k : Nat) : ∀ g, (k + 1) * Zg k g ≤ Zg k (g + 1) ∧ 1 ≤ Zg k g
  | 0 => ⟨by rw [genus_one, show Zg k 0 = 1 from rfl]; lib_natb_le, Nat.le_refl 1⟩
  | g + 1 => by
    have ih := ratio_pos k g
    have p : 1 ≤ Zg k (g + 1) := Nat.le_trans (by have := ih.2; lib_natb_le [Nat.mul_le_mul_left (k + 1) this]) ih.1
    refine ⟨?_, p⟩
    have c := log_convex k g
    match Nat.le.dest ih.2 with
    | ⟨z, hz⟩ =>
      apply le_of_mul _ _ z
      rw [show z + 1 = Zg k g by rw [← hz]; exact Nat.add_comm _ _]
      have u := Nat.mul_le_mul_right (Zg k (g + 1)) ih.1
      show (k + 1) * Zg k (g + 1) * Zg k g ≤ Zg k (g + 2) * Zg k g
      generalize Zg k g = x at c u ⊢; generalize Zg k (g + 1) = y at c u ⊢; generalize Zg k (g + 2) = w at c ⊢
      lib_natb_le [u, c]

/-- **Each handle multiplies the count by at least k + 1.** -/
theorem ratio (k g : Nat) : (k + 1) * Zg k g ≤ Zg k (g + 1) := (ratio_pos k g).1

theorem pow_le (k : Nat) : ∀ g, (k + 1) ^ g ≤ Zg k g
  | 0 => Nat.le_refl 1
  | g + 1 => by
    show (k + 1) ^ g * (k + 1) ≤ _
    exact Nat.le_trans (by have := Nat.mul_le_mul_left (k + 1) (pow_le k g); lib_natb_le [this]) (ratio k g)

/-- **Spot checks.** -/
theorem conv_check : Zg 2 2 * Zg 2 2 = 100 ∧ Zg 2 1 * Zg 2 3 = 108 ∧ Zg 1 2 * Zg 1 2 = Zg 1 1 * Zg 1 3 := by decide

end LibSU2LevelConv

#print axioms LibSU2LevelConv.sq_le
#print axioms LibSU2LevelConv.cs_step
#print axioms LibSU2LevelConv.cs
#print axioms LibSU2LevelConv.cs2
#print axioms LibSU2LevelConv.Hp_symm
#print axioms LibSU2LevelConv.glue
#print axioms LibSU2LevelConv.glue2
#print axioms LibSU2LevelConv.conv_even
#print axioms LibSU2LevelConv.conv_odd
#print axioms LibSU2LevelConv.log_convex
#print axioms LibSU2LevelConv.le_of_mul
#print axioms LibSU2LevelConv.ratio_pos
#print axioms LibSU2LevelConv.ratio
#print axioms LibSU2LevelConv.pow_le
#print axioms LibSU2LevelConv.conv_check
