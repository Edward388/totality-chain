/-
  lib/SU2LevelAreaBd.lean — T46 shared library: bounds for the weighted sums W(g, n) of lib/SU2LevelArea, for every
  level k, genus g, number of points n and natural-number weight f.
    cg_dim, fus_dim    Σ_(n<M) fus k i j n (n + 1) ≤ (i + 1)(j + 1)
    Dm k f             Σ_(a≤k) f a (a + 1)
    Mu_dim, Mp_dim     Σ_(x≤k) Mp k f n i x (x + 1) ≤ (Dm k f)^n (i + 1)
    Wg_upper           Wg k f 0 n ≤ (Dm k f)^n;   Hf_upper   Σ_(x≤k) Hf k f 0 n x (x + 1) ≤ (Dm k f)^n
    Wg_super           Wg k f g a * Wg k f h b ≤ Wg k f (g + h) (a + b)
    Wg_step            f 0 * Wg k f g n ≤ Wg k f g (n + 1)
    Wg_lower           (f 0)^n * Zg k g ≤ Wg k f g n
    bd_check           spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelArea
import lib.SU2LevelMono

namespace LibSU2LevelAreaBd
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelUpper LibSU2LevelConv LibSU2LevelMono LibSU2LevelArea

theorem dl_dim (a : Nat) (F : Nat → Nat) : ∀ M, sN (fun n => dl a n * F n) M ≤ F a
  | 0 => Nat.zero_le _
  | M + 1 => by
    show sN (fun n => dl a n * F n) M + dl a M * F M ≤ F a
    match Nat.decEq a M with
    | isTrue e =>
      rw [sN_zero (fun n => dl a n * F n) M (fun n hn => by
        show dl a n * F n = 0
        rw [dl_ne a n (fun h => Nat.lt_irrefl n (by rw [← h, e] at hn ⊢; exact hn)), Nat.zero_mul]), e, dl_self]
      exact Nat.le_of_eq (by lib_nat)
    | isFalse e => rw [dl_ne a M e, Nat.zero_mul]; exact dl_dim a F M

theorem sN_add (f g : Nat → Nat) : ∀ M, sN (fun n => f n + g n) M = sN f M + sN g M
  | 0 => rfl
  | M + 1 => by
    show sN (fun n => f n + g n) M + (f M + g M) = sN f M + f M + (sN g M + g M)
    rw [sN_add f g M]; generalize sN f M = a; generalize sN g M = b; lib_nat

/-- **Dimensions of a product: at most (i + 1)(j + 1).** -/
theorem cg_dim (M : Nat) : ∀ i j, sN (fun n => cg i j n * (n + 1)) M ≤ (i + 1) * (j + 1)
  | 0, j => Nat.le_trans (dl_dim j (fun n => n + 1) M) (by lib_natb_le)
  | i + 1, 0 => Nat.le_trans (dl_dim (i + 1) (fun n => n + 1) M) (by lib_natb_le)
  | i + 1, j + 1 => by
    rw [sN_congr _ (fun n => cg i j n * (n + 1) + dl (i + j + 2) n * (n + 1)) (fun n => by
      rw [cg_s]; generalize cg i j n = a; generalize dl (i + j + 2) n = b; lib_nat) M, sN_add]
    have a := cg_dim M i j
    have b := dl_dim (i + j + 2) (fun n => n + 1) M
    have b' : sN (fun n => dl (i + j + 2) n * (n + 1)) M ≤ i + j + 2 + 1 := b
    lib_natb_le [a, b']

theorem fus_le_cg (k i j n : Nat) : fus k i j n ≤ cg i j n := by
  match Nat.lt_or_ge (k + k) (i + j + n) with
  | Or.inl h => rw [fus_out k i j n h]; exact Nat.zero_le _
  | Or.inr h => rw [fus_in k i j n h]; exact Nat.le_refl _

theorem fus_dim (k i j M : Nat) : sN (fun n => fus k i j n * (n + 1)) M ≤ (i + 1) * (j + 1) :=
  Nat.le_trans (sN_le_lt _ _ M (fun n _ => Nat.mul_le_mul_right (n + 1) (fus_le_cg k i j n))) (cg_dim M i j)

/-- Dimension of the weight. -/
def Dm (k : Nat) (f : Nat → Nat) : Nat := sN (fun a => f a * (a + 1)) (k + 1)

theorem Mu_dim (k : Nat) (f : Nat → Nat) (i : Nat) : sN (fun x => Mu k f i x * (x + 1)) (k + 1) ≤ Dm k f * (i + 1) := by
  show sN (fun x => sN (fun a => f a * fus k i a x) (k + 1) * (x + 1)) (k + 1) ≤ _
  rw [← sN_assoc f (fun a x => fus k i a x) (fun x => x + 1) (k + 1)]
  refine Nat.le_trans (sN_le_lt _ (fun a => (i + 1) * (f a * (a + 1))) _ (fun a _ => ?_)) (Nat.le_of_eq ?_)
  · have h := Nat.mul_le_mul_left (f a) (fus_dim k i a (k + 1))
    exact Nat.le_trans h (by lib_natb_le)
  · rw [sN_mul_l]; exact Nat.mul_comm _ _

/-- **Growth of the total dimension.** -/
theorem Mp_dim (k : Nat) (f : Nat → Nat) : ∀ n i, i ≤ k → sN (fun x => Mp k f n i x * (x + 1)) (k + 1) ≤ Dm k f ^ n * (i + 1)
  | 0, i, _ => Nat.le_trans (dl_dim i (fun x => x + 1) (k + 1)) (by show i + 1 ≤ 1 * (i + 1); lib_natb_le)
  | n + 1, i, _ => by
    show sN (fun x => sN (fun m => Mu k f i m * Mp k f n m x) (k + 1) * (x + 1)) (k + 1) ≤ Dm k f ^ n * Dm k f * (i + 1)
    rw [← sN_assoc (Mu k f i) (Mp k f n) (fun x => x + 1) (k + 1)]
    refine Nat.le_trans (sN_le_lt _ (fun m => Dm k f ^ n * (Mu k f i m * (m + 1))) _ (fun m hm => ?_)) ?_
    · have h := Nat.mul_le_mul_left (Mu k f i m) (Mp_dim k f n m (Nat.le_of_lt_succ hm))
      refine Nat.le_trans h (Nat.le_of_eq ?_)
      generalize Dm k f ^ n = a; generalize Mu k f i m = b; lib_nat
    · rw [sN_mul_l]
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Mu_dim k f i)) (Nat.le_of_eq ?_)
      generalize Dm k f ^ n = a; generalize Dm k f = b; lib_nat

theorem Hf_zero (k : Nat) (f : Nat → Nat) (n x : Nat) : Hf k f 0 n x = Mp k f n 0 x :=
  dl_left k (fun m => Mp k f n m x) 0 (Nat.zero_le k)

theorem Hf_upper (k : Nat) (f : Nat → Nat) (n : Nat) : sN (fun x => Hf k f 0 n x * (x + 1)) (k + 1) ≤ Dm k f ^ n := by
  rw [sN_congr _ (fun x => Mp k f n 0 x * (x + 1)) (fun x => by rw [Hf_zero]) (k + 1)]
  exact Nat.le_trans (Mp_dim k f n 0 (Nat.zero_le k)) (by lib_natb_le)

/-- **Upper bound on the sphere.** -/
theorem Wg_upper (k : Nat) (f : Nat → Nat) (n : Nat) : Wg k f 0 n ≤ Dm k f ^ n :=
  Nat.le_trans (by
    have h := sN_head (fun x => Hf k f 0 n x * (x + 1)) k
    have h' : Hf k f 0 n 0 * (0 + 1) ≤ _ := h
    rw [Nat.zero_add, Nat.mul_one] at h'; exact h') (Hf_upper k f n)

/-- **Supermultiplicative in the genus and the number of points.** -/
theorem Wg_super (k : Nat) (f : Nat → Nat) (g h a b : Nat) : Wg k f g a * Wg k f h b ≤ Wg k f (g + h) (a + b) := by
  rw [Wg_glue k f g h a b]; exact sN_head (fun x => Hf k f g a x * Hf k f h b x) k

/-- **One more weighted point multiplies by at least f 0.** -/
theorem Wg_step (k : Nat) (f : Nat → Nat) (g n : Nat) : f 0 * Wg k f g n ≤ Wg k f g (n + 1) := by
  have h := Wg_super k f g 0 n 1
  rw [Wg_one, Nat.mul_comm] at h; exact h

theorem Wg_lower (k : Nat) (f : Nat → Nat) (g : Nat) : ∀ n, f 0 ^ n * Zg k g ≤ Wg k f g n
  | 0 => by rw [Wg_zero]; show 1 * _ ≤ _; lib_natb_le
  | n + 1 => by
    refine Nat.le_trans ?_ (Wg_step k f g n)
    show f 0 ^ n * f 0 * Zg k g ≤ _
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (f 0) (Wg_lower k f g n))
    generalize f 0 ^ n = a; generalize f 0 = b; generalize Zg k g = c; lib_nat

/-- **Spot checks with the weight f(a) = 3 - a at level 2.** -/
theorem bd_check : Dm 2 (fun a => 3 - a) = 10 ∧ Wg 2 (fun a => 3 - a) 0 2 = 14 ∧ sN (fun n => fus 3 2 2 n * (n + 1)) 4 = 4 ∧
    sN (fun n => fus 4 2 2 n * (n + 1)) 5 = 9 := by decide

end LibSU2LevelAreaBd

#print axioms LibSU2LevelAreaBd.dl_dim
#print axioms LibSU2LevelAreaBd.sN_add
#print axioms LibSU2LevelAreaBd.cg_dim
#print axioms LibSU2LevelAreaBd.fus_le_cg
#print axioms LibSU2LevelAreaBd.fus_dim
#print axioms LibSU2LevelAreaBd.Mu_dim
#print axioms LibSU2LevelAreaBd.Mp_dim
#print axioms LibSU2LevelAreaBd.Hf_zero
#print axioms LibSU2LevelAreaBd.Hf_upper
#print axioms LibSU2LevelAreaBd.Wg_upper
#print axioms LibSU2LevelAreaBd.Wg_super
#print axioms LibSU2LevelAreaBd.Wg_step
#print axioms LibSU2LevelAreaBd.Wg_lower
#print axioms LibSU2LevelAreaBd.bd_check
