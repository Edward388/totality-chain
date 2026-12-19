/-
  lib/SU2LevelArea.lean — T46 shared library: surfaces of genus g with n marked points at level k, each point
  summed over the labels a with weight f a. At infinite level and genus 0 this is the integral of (Σ_a f a chi_a)^n; it
  is not the lattice Yang-Mills sum of area n, where the weights are convolved and not multiplied.
    Mu_symm        the multiplication matrix of f is symmetric
    Mp k f n       its n-th power;  Mp_add, Mp_mu, Mp_symm
    Wg k f g n     Σ_(m≤k) Hp k g 0 m * Mp k f n m 0
    Wg_zero        no points: Wg k f g 0 = Zg k g;   Wg_one   Wg k f 0 1 = f 0
    Wg_glue        Wg k f (g + h) (a + b) = Σ_(x≤k) Hf k f g a x * Hf k f h b x  (cut into two pieces)
    Wg_cs          (Wg k f (g + h) (a + b))^2 ≤ Wg k f (g + g) (a + a) * Wg k f (h + h) (b + b)
    Wg_handle      the weight tr_ k is a handle: Wg k (tr_ k) g n = Zg k (g + n)
    Wg_mono        f ≤ f' on the labels  ->  Wg k f g n ≤ Wg k f' g n
    area_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelPos

namespace LibSU2LevelArea
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelCur LibSU2LevelRow LibSU2LevelChain
  LibSU2LevelHandle LibSU2LevelSurf LibSU2LevelUpper LibSU2LevelConv

theorem Mu_symm (k : Nat) (f : Nat → Nat) (i n : Nat) : Mu k f i n = Mu k f n i :=
  sN_congr _ _ (fun a => congrArg (f a * ·) (fus_rev k i a n)) _

/-- Powers of the multiplication matrix of f. -/
def Mp (k : Nat) (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => dl
  | n + 1 => fun i x => sN (fun m => Mu k f i m * Mp k f n m x) (k + 1)

theorem Mp_one (k : Nat) (f : Nat → Nat) (i x : Nat) (hx : x ≤ k) : Mp k f 1 i x = Mu k f i x := (sum_delta (Mu k f i) x k).1 hx

theorem dl_left (k : Nat) (F : Nat → Nat) (i : Nat) (hi : i ≤ k) : sN (fun m => dl i m * F m) (k + 1) = F i := by
  rw [sN_congr _ (fun m => F m * dl m i) (fun m => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm])]
  exact (sum_delta F i k).1 hi

/-- **Powers add.** -/
theorem Mp_add (k : Nat) (f : Nat → Nat) (b x : Nat) : ∀ a i, i ≤ k → Mp k f (a + b) i x = sN (fun m => Mp k f a i m * Mp k f b m x) (k + 1)
  | 0, i, hi => by
    rw [Nat.zero_add]; exact (dl_left k (fun m => Mp k f b m x) i hi).symm
  | a + 1, i, _ => by
    rw [Nat.succ_add]
    show sN (fun m => Mu k f i m * Mp k f (a + b) m x) (k + 1) = sN (fun m => sN (fun l => Mu k f i l * Mp k f a l m) (k + 1) * Mp k f b m x) (k + 1)
    rw [← sN_assoc (Mu k f i) (Mp k f a) (fun m => Mp k f b m x) (k + 1)]
    exact sN_congr_lt _ _ _ (fun m hm => by rw [Mp_add k f b x a m (Nat.le_of_lt_succ hm)])

theorem Mp_symm (k : Nat) (f : Nat → Nat) : ∀ n i x, i ≤ k → x ≤ k → Mp k f n i x = Mp k f n x i
  | 0, i, x, _, _ => LibSU2PathSym.dl_symm i x
  | n + 1, i, x, hi, hx => by
    rw [Mp_add k f 1 i n x hx]
    show sN (fun m => Mu k f i m * Mp k f n m x) (k + 1) = _
    refine sN_congr_lt _ _ _ (fun m hm => ?_)
    have h := Nat.le_of_lt_succ hm
    show _ = Mp k f n x m * Mp k f 1 m i
    rw [Mp_one k f m i hi, Mu_symm k f i m, Mp_symm k f n m x h hx]; exact Nat.mul_comm _ _

/-- **Every power is multiplication by its vacuum row.** -/
theorem Mp_mu (k : Nat) (f : Nat → Nat) : ∀ n i x, i ≤ k → x ≤ k → Mp k f n i x = Mu k (Mp k f n 0) i x
  | 0, i, x, hi, hx => Hp_mu k 0 i x hi hx
  | n + 1, i, x, hi, hx => by
    have l : Mp k f (n + 1) i x = sN (fun m => Mu k f i m * Mu k (Mp k f n 0) m x) (k + 1) :=
      sN_congr_lt _ _ _ (fun m hm => by rw [Mp_mu k f n m x (Nat.le_of_lt_succ hm) hx])
    rw [l, Mu_comp k f (Mp k f n 0) i x hi hx]
    refine sN_congr_lt _ _ _ (fun a ha => congrArg (· * fus k i a x) ?_)
    show sN (fun b => f b * Mu k (Mp k f n 0) b a) (k + 1) = sN (fun m => Mu k f 0 m * Mp k f n m a) (k + 1)
    exact sN_congr_lt _ _ _ (fun b hb => by
      rw [Mu_vac k f b (Nat.le_of_lt_succ hb), Mp_mu k f n b a (Nat.le_of_lt_succ hb) (Nat.le_of_lt_succ ha)])

/-- **Handles commute with weights.** -/
theorem Mp_hp (k : Nat) (f : Nat → Nat) (n g i x : Nat) (hi : i ≤ k) (hx : x ≤ k) :
    sN (fun m => Mp k f n i m * Hp k g m x) (k + 1) = sN (fun m => Hp k g i m * Mp k f n m x) (k + 1) := by
  rw [sN_congr_lt (fun m => Mp k f n i m * Hp k g m x) (fun m => Mu k (Mp k f n 0) i m * Mu k (Hp k g 0) m x) (k + 1)
      (fun m hm => by rw [Mp_mu k f n i m hi (Nat.le_of_lt_succ hm), Hp_mu k g m x (Nat.le_of_lt_succ hm) hx]),
    Mu_commute k _ _ i x hi hx]
  exact sN_congr_lt _ _ _ (fun m hm => by
    rw [← Mp_mu k f n m x (Nat.le_of_lt_succ hm) hx, ← Hp_mu k g i m hi (Nat.le_of_lt_succ hm)])

/-- Surface of genus g with n weighted points and one boundary circle labelled x. -/
def Hf (k : Nat) (f : Nat → Nat) (g n x : Nat) : Nat := sN (fun m => Hp k g 0 m * Mp k f n m x) (k + 1)

/-- Closed surface of genus g with n weighted points. -/
def Wg (k : Nat) (f : Nat → Nat) (g n : Nat) : Nat := Hf k f g n 0

theorem Wg_zero (k : Nat) (f : Nat → Nat) (g : Nat) : Wg k f g 0 = Zg k g := (sum_delta (Hp k g 0) 0 k).1 (Nat.zero_le k)

theorem Wg_one (k : Nat) (f : Nat → Nat) : Wg k f 0 1 = f 0 :=
  (dl_left k (fun m => Mp k f 1 m 0) 0 (Nat.zero_le k)).trans
    ((Mp_one k f 0 0 (Nat.zero_le k)).trans (Mu_vac k f 0 (Nat.zero_le k)))

/-- **Cutting a weighted surface into two pieces.** -/
theorem Wg_glue (k : Nat) (f : Nat → Nat) (g h a b : Nat) :
    Wg k f (g + h) (a + b) = sN (fun x => Hf k f g a x * Hf k f h b x) (k + 1) := by
  have half : ∀ x, x ≤ k → Hf k f h b x = sN (fun m => Hp k h x m * Mp k f b m 0) (k + 1) := fun x hx => by
    rw [← Mp_hp k f b h x 0 hx (Nat.zero_le k)]
    refine sN_congr_lt _ _ _ (fun m hm => ?_)
    have h' := Nat.le_of_lt_succ hm
    show Hp k h 0 m * Mp k f b m x = _
    rw [Hp_symm k h 0 m (Nat.zero_le k) h', Mp_symm k f b m x h' hx]; exact Nat.mul_comm _ _
  have inner : ∀ i, i ≤ k → sN (fun x => Mp k f a i x * sN (fun m => Hp k h x m * Mp k f b m 0) (k + 1)) (k + 1)
      = sN (fun x => Hp k h i x * Mp k f (a + b) x 0) (k + 1) := fun i hi => by
    rw [sN_assoc (Mp k f a i) (Hp k h) (fun m => Mp k f b m 0) (k + 1),
      sN_congr_lt _ (fun m => sN (fun x => Hp k h i x * Mp k f a x m) (k + 1) * Mp k f b m 0) (k + 1)
        (fun m hm => congrArg (· * Mp k f b m 0) (Mp_hp k f a h i m hi (Nat.le_of_lt_succ hm))),
      ← sN_assoc (Hp k h i) (Mp k f a) (fun m => Mp k f b m 0) (k + 1)]
    exact sN_congr_lt _ _ _ (fun x hx => by rw [Mp_add k f b 0 a x (Nat.le_of_lt_succ hx)])
  rw [sN_congr_lt (fun x => Hf k f g a x * Hf k f h b x)
      (fun x => sN (fun i => Hp k g 0 i * Mp k f a i x) (k + 1) * sN (fun m => Hp k h x m * Mp k f b m 0) (k + 1)) (k + 1)
      (fun x hx => by rw [half x (Nat.le_of_lt_succ hx)]; rfl),
    ← sN_assoc (Hp k g 0) (Mp k f a) (fun x => sN (fun m => Hp k h x m * Mp k f b m 0) (k + 1)) (k + 1),
    sN_congr_lt _ (fun i => Hp k g 0 i * sN (fun x => Hp k h i x * Mp k f (a + b) x 0) (k + 1)) (k + 1)
      (fun i hi => congrArg (Hp k g 0 i * ·) (inner i (Nat.le_of_lt_succ hi))),
    sN_assoc (Hp k g 0) (Hp k h) (fun x => Mp k f (a + b) x 0) (k + 1)]
  exact sN_congr _ _ (fun x => by rw [Hp_add k h x g 0 (Nat.zero_le k)]) _

/-- **Log-convexity in the genus and the number of points together.** -/
theorem Wg_cs (k : Nat) (f : Nat → Nat) (g h a b : Nat) :
    Wg k f (g + h) (a + b) * Wg k f (g + h) (a + b) ≤ Wg k f (g + g) (a + a) * Wg k f (h + h) (b + b) := by
  rw [Wg_glue k f g h a b, Wg_glue k f g g a a, Wg_glue k f h h b b]; exact cs _ _ _

theorem Mp_handle (k : Nat) : ∀ n i x, i ≤ k → x ≤ k → Mp k (tr_ k) n i x = Hp k n i x
  | 0, _, _, _, _ => rfl
  | n + 1, i, x, hi, hx => sN_congr_lt _ _ _ (fun m hm => by
      rw [← Hd_mu k i m hi (Nat.le_of_lt_succ hm), Mp_handle k n m x (Nat.le_of_lt_succ hm) hx])

/-- **A handle is the weight tr.** -/
theorem Wg_handle (k g n : Nat) : Wg k (tr_ k) g n = Zg k (g + n) := by
  refine Eq.trans ?_ (Hp_add k n 0 g 0 (Nat.zero_le k)).symm
  exact sN_congr_lt _ _ _ (fun m hm => by rw [Mp_handle k n m 0 (Nat.le_of_lt_succ hm) (Nat.zero_le k)])

theorem Mp_mono (k : Nat) (f f' : Nat → Nat) (h : ∀ a, a ≤ k → f a ≤ f' a) : ∀ n i x, Mp k f n i x ≤ Mp k f' n i x
  | 0, _, _ => Nat.le_refl _
  | n + 1, _, x => sN_le_lt _ _ _ (fun m _ =>
      Nat.mul_le_mul (sN_le_lt _ _ _ (fun a ha => Nat.mul_le_mul_right _ (h a (Nat.le_of_lt_succ ha)))) (Mp_mono k f f' h n m x))

/-- **Monotone in the weight.** -/
theorem Wg_mono (k : Nat) (f f' : Nat → Nat) (h : ∀ a, a ≤ k → f a ≤ f' a) (g n : Nat) : Wg k f g n ≤ Wg k f' g n :=
  sN_le_lt _ _ _ (fun m _ => Nat.mul_le_mul_left _ (Mp_mono k f f' h n m 0))

/-- **Spot checks with the weight f(a) = 3 - a at level 2.** -/
theorem area_check : Wg 2 (fun a => 3 - a) 0 1 = 3 ∧ Wg 2 (fun a => 3 - a) 0 2 = 14 ∧ Wg 2 (fun a => 3 - a) 1 1 = 10 ∧
    Wg 2 (fun a => 3 - a) 1 2 = 52 := by decide

end LibSU2LevelArea

#print axioms LibSU2LevelArea.Mu_symm
#print axioms LibSU2LevelArea.Mp_one
#print axioms LibSU2LevelArea.dl_left
#print axioms LibSU2LevelArea.Mp_add
#print axioms LibSU2LevelArea.Mp_symm
#print axioms LibSU2LevelArea.Mp_mu
#print axioms LibSU2LevelArea.Mp_hp
#print axioms LibSU2LevelArea.Wg_zero
#print axioms LibSU2LevelArea.Wg_one
#print axioms LibSU2LevelArea.Wg_glue
#print axioms LibSU2LevelArea.Wg_cs
#print axioms LibSU2LevelArea.Mp_handle
#print axioms LibSU2LevelArea.Wg_handle
#print axioms LibSU2LevelArea.Mp_mono
#print axioms LibSU2LevelArea.Wg_mono
#print axioms LibSU2LevelArea.area_check
