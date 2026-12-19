/-
  lib/SU2LevelAreaStab.lean — T46 shared library: the weighted sphere sums of lib/SU2LevelArea no longer depend on
  the level once 2k ≥ n r, for a weight f that vanishes on the labels above r.
    Mu_far, Mp_far     entries vanish when the labels are more than r (n r) apart
    Mu_stable          i + r + x ≤ 2k  ->  Mu (k + 1) f i x = Mu k f i x
    Mp_stable          i + n r + x ≤ 2k  ->  Mp (k + 1) f n i x = Mp k f n i x
    Hf_stable, Wg_stable    Wg (k + d) f 0 n = Wg k f 0 n for n r ≤ 2k
    Wg_level_mono      Wg k f g n ≤ Wg (k + 1) f g n for every weight, genus and n
    astab_check        spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelAreaBd
import lib.SU2LevelStab

namespace LibSU2LevelAreaStab
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelHandle LibSU2LevelMono
  LibSU2LevelStab LibSU2LevelArea LibSU2LevelAreaBd

theorem Mu_far (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) (i x : Nat) (h : i + r < x) : Mu k f i x = 0 := by
  refine sN_zero _ _ (fun a _ => ?_)
  match Nat.lt_or_ge r a with
  | Or.inl h1 => rw [hf a h1, Nat.zero_mul]
  | Or.inr h1 =>
    have h' : i + r + 1 ≤ x := h
    rw [fus_of_zero k i a x (cg_far_n i a x (by show i + a + 1 ≤ x; lib_natb_le [h1, h'])), Nat.mul_zero]

theorem Mp_far (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) : ∀ n i x, n * r + x < i → Mp k f n i x = 0
  | 0, i, x, h => dl_ne i x (fun e => by
      rw [Nat.zero_mul, Nat.zero_add, e] at h; exact Nat.lt_irrefl x h)
  | n + 1, i, x, h => by
    have h' : (n + 1) * r + x + 1 ≤ i := h
    refine sN_zero _ _ (fun m _ => ?_)
    match Nat.lt_or_ge (n * r + x) m with
    | Or.inl h1 => rw [Mp_far k r f hf n m x h1, Nat.mul_zero]
    | Or.inr h1 =>
      rw [Mu_symm, Mu_far k r f hf m i (by show m + r + 1 ≤ i; lib_natb_le [h1, h']), Nat.zero_mul]

/-- **One weighted point: i + r + x ≤ 2k.** -/
theorem Mu_stable (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) (i x : Nat) (h : i + r + x ≤ k + k) :
    Mu (k + 1) f i x = Mu k f i x := by
  have term : ∀ a, f a * fus (k + 1) i a x = f a * fus k i a x := fun a => by
    match Nat.lt_or_ge r a with
    | Or.inl h1 => rw [hf a h1, Nat.zero_mul, Nat.zero_mul]
    | Or.inr h1 => rw [fus_stable k i a x (by lib_natb_le [h1, h])]
  show sN (fun a => f a * fus (k + 1) i a x) (k + 1) + f (k + 1) * fus (k + 1) i (k + 1) x = _
  rw [sN_congr _ _ term (k + 1), term (k + 1), fus_wall_j k i x, Nat.mul_zero]; rfl

theorem Mu_wall (k : Nat) (f : Nat → Nat) (i : Nat) : Mu k f i (k + 1) = 0 :=
  sN_zero _ _ (fun a _ => by rw [fus_wall_n k i a, Nat.mul_zero])

/-- **Stable range of the transfer matrix: i + n r + x ≤ 2k.** -/
theorem Mp_stable (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) : ∀ n i x, i + n * r + x ≤ k + k →
    Mp (k + 1) f n i x = Mp k f n i x
  | 0, _, _, _ => rfl
  | n + 1, i, x, h => by
    have term : ∀ m, Mu (k + 1) f i m * Mp (k + 1) f n m x = Mu k f i m * Mp k f n m x := fun m => by
      match Nat.lt_or_ge (i + r) m with
      | Or.inl h1 => rw [Mu_far (k + 1) r f hf i m h1, Mu_far k r f hf i m h1, Nat.zero_mul, Nat.zero_mul]
      | Or.inr h1 =>
        match Nat.lt_or_ge (n * r + x) m with
        | Or.inl h2 => rw [Mp_far (k + 1) r f hf n m x h2, Mp_far k r f hf n m x h2, Nat.mul_zero, Nat.mul_zero]
        | Or.inr h2 => rw [Mu_stable k r f hf i m (by lib_natb_le [h2, h]), Mp_stable k r f hf n m x (by lib_natb_le [h1, h])]
    show sN (fun m => Mu (k + 1) f i m * Mp (k + 1) f n m x) (k + 1) + Mu (k + 1) f i (k + 1) * Mp (k + 1) f n (k + 1) x = _
    rw [sN_congr _ _ term (k + 1), term (k + 1), Mu_wall k f i, Nat.zero_mul]; rfl

theorem Hf_stable (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) (n x : Nat) (h : n * r + x ≤ k + k) :
    Hf (k + 1) f 0 n x = Hf k f 0 n x := by
  rw [Hf_zero, Hf_zero]; exact Mp_stable k r f hf n 0 x (by rw [Nat.zero_add]; exact h)

/-- **The sphere sum is constant in the level from 2k = n r on.** -/
theorem Wg_stable (k r : Nat) (f : Nat → Nat) (hf : ∀ a, r < a → f a = 0) (n : Nat) (h : n * r ≤ k + k) : ∀ d,
    Wg (k + d) f 0 n = Wg k f 0 n
  | 0 => rfl
  | d + 1 => (Hf_stable (k + d) r f hf n 0 (by lib_natb_le [h])).trans (Wg_stable k r f hf n h d)

theorem Mp_level (k : Nat) (f : Nat → Nat) : ∀ n i x, Mp k f n i x ≤ Mp (k + 1) f n i x
  | 0, _, _ => Nat.le_refl _
  | n + 1, i, x => sN_grow _ _ (fun m => Nat.mul_le_mul
      (sN_grow _ _ (fun a => Nat.mul_le_mul_left (f a) (fus_mono k i a m)) (k + 1)) (Mp_level k f n m x)) (k + 1)

/-- **Monotone in the level.** -/
theorem Wg_level_mono (k : Nat) (f : Nat → Nat) (g n : Nat) : Wg k f g n ≤ Wg (k + 1) f g n :=
  sN_grow _ _ (fun m => Nat.mul_le_mul (Hp_mono k g 0 m) (Mp_level k f n m 0)) (k + 1)

/-- **Spot checks with the weight f(0) = 2, f(1) = 1 (r = 1).** -/
theorem astab_check : Wg 1 (fun a => 2 - a) 0 4 = 41 ∧ Wg 2 (fun a => 2 - a) 0 4 = 42 ∧ Wg 3 (fun a => 2 - a) 0 4 = 42 := by decide

end LibSU2LevelAreaStab

#print axioms LibSU2LevelAreaStab.Mu_far
#print axioms LibSU2LevelAreaStab.Mp_far
#print axioms LibSU2LevelAreaStab.Mu_stable
#print axioms LibSU2LevelAreaStab.Mu_wall
#print axioms LibSU2LevelAreaStab.Mp_stable
#print axioms LibSU2LevelAreaStab.Hf_stable
#print axioms LibSU2LevelAreaStab.Wg_stable
#print axioms LibSU2LevelAreaStab.Mp_level
#print axioms LibSU2LevelAreaStab.Wg_level_mono
#print axioms LibSU2LevelAreaStab.astab_check
