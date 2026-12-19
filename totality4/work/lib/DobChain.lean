/-
  lib/DobChain.lean — T46 shared library: an explicit coupled chain that satisfies the Dobrushin condition for every
  length (lib/Dobrushin).
    States are lists of L booleans.  In one step the site i takes the value b with weight
      m + [b = s_i] + [b = s_(i+1)]      (total 2 m + 2; beyond the end the value false is read),
    so each site copies itself or its right neighbour, with noise of strength m.
    TV_add, TV_rfl   distances of one-site weights add; equal weights have distance 0
    nth_df       states differing only at j have the same value at i, or i = j
    chain_tv     the influence of j on i is at most [j = i] + [j = i + 1]
    chain_col    the influences on one site add up to at most 2
    chain_mix    (m + 1)^n P^n f (s) ≤ (m + 1)^n P^n f (s') + (W^L)^n Σ_j d_j
    chain_site   for the value at any one site k the last sum is at most 1, for every length L
    chain_check  spot check, where the bound is an equality
  For m ≥ 1 this is a rate 1 / (m + 1) < 1 that does not depend on L.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Dobrushin

namespace LibDobChain
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin

/-! ## Distances of one-site weights -/

theorem TV_add {X : Type} (l : List X) (w w' v v' : X → Nat) (c d : Nat) (h : TV l w w' c) (k : TV l v v' d) :
    TV l (fun b => w b + v b) (fun b => w' b + v' b) (c + d) := by
  obtain ⟨r, u, u', e, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨r2, t, t', e2, k1, k2, k3, k4, k5⟩ := k
  refine ⟨fun b => r b + r2 b, fun b => u b + t b, fun b => u' b + t' b, e + e2, fun b => ?_, fun b => ?_, ?_, ?_, Nat.add_le_add h5 k5⟩
  · show w b + v b = r b + r2 b + (u b + t b)
    rw [h1 b, k1 b]; generalize r b = x; generalize u b = y; generalize r2 b = z; generalize t b = q; lib_nat
  · show w' b + v' b = r b + r2 b + (u' b + t' b)
    rw [h2 b, k2 b]; generalize r b = x; generalize u' b = y; generalize r2 b = z; generalize t' b = q; lib_nat
  · rw [← h3, ← k3]; exact sum_add natS u t l
  · rw [← h4, ← k4]; exact sum_add natS u' t' l

theorem zsum {X : Type} : ∀ l : List X, sum natS (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sum natS (fun _ => 0) l = 0; rw [zsum l]

theorem TV_rfl {X : Type} (l : List X) (w : X → Nat) (c : Nat) : TV l w w c :=
  ⟨w, fun _ => 0, fun _ => 0, 0, fun _ => rfl, fun _ => rfl, zsum l, zsum l, Nat.zero_le c⟩

/-! ## The chain -/

/-- The value at a site; false beyond the end. -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | a :: c, i => match i with
    | 0 => a
    | i + 1 => nth c i

/-- 1 if the sites agree, else 0. -/
def dl : Nat → Nat → Nat
  | 0 => fun i => match i with
    | 0 => 1
    | _ + 1 => 0
  | j + 1 => fun i => match i with
    | 0 => 0
    | i + 1 => dl j i

/-- 1 if the values agree, else 0. -/
def eqb (x b : Bool) : Nat := cond (xor x b) 0 1

theorem dl_self : ∀ j, dl j j = 1
  | 0 => rfl
  | j + 1 => dl_self j

theorem nth_df {j : Nat} {s s' : List Bool} (h : Df j s s') : ∀ i, nth s i = nth s' i ∨ dl j i = 1 := by
  induction h with
  | here a b c => exact fun i => match i with
    | 0 => Or.inr rfl
    | _ + 1 => Or.inl rfl
  | there a h ih => exact fun i => match i with
    | 0 => Or.inl rfl
    | i + 1 => ih i

theorem eqb_tv : ∀ x y : Bool, TV [true, false] (eqb x) (eqb y) 1
  | true, true => TV_rfl _ _ _
  | false, false => TV_rfl _ _ _
  | true, false => ⟨fun _ => 0, eqb true, eqb false, 1, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl, rfl, rfl, Nat.le_refl 1⟩
  | false, true => ⟨fun _ => 0, eqb false, eqb true, 1, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl, rfl, rfl, Nat.le_refl 1⟩

/-- The one-site weights. -/
def cw (m : Nat) (s : List Bool) (i : Nat) (b : Bool) : Nat := m + (eqb (nth s i) b + eqb (nth s (i + 1)) b)

/-- The influences. -/
def CC (j i : Nat) : Nat := dl j i + dl j (i + 1)

theorem cw_total (m : Nat) (s : List Bool) (i : Nat) : sum natS (cw m s i) [true, false] = 2 * m + 2 := by
  show m + (eqb (nth s i) true + eqb (nth s (i + 1)) true) + (m + (eqb (nth s i) false + eqb (nth s (i + 1)) false) + 0) = 2 * m + 2
  generalize nth s i = x; generalize nth s (i + 1) = y
  match x, y with
  | true, true => exact (show m + (1 + 1) + (m + (0 + 0) + 0) = 2 * m + 2 by lib_nat)
  | true, false => exact (show m + (1 + 0) + (m + (0 + 1) + 0) = 2 * m + 2 by lib_nat)
  | false, true => exact (show m + (0 + 1) + (m + (1 + 0) + 0) = 2 * m + 2 by lib_nat)
  | false, false => exact (show m + (0 + 0) + (m + (1 + 1) + 0) = 2 * m + 2 by lib_nat)

theorem one_tv {j : Nat} {s s' : List Bool} (h : Df j s s') (i : Nat) : TV [true, false] (eqb (nth s i)) (eqb (nth s' i)) (dl j i) :=
  match nth_df h i with
  | Or.inl e => by rw [e]; exact TV_rfl _ _ _
  | Or.inr e => by rw [e]; exact eqb_tv _ _

/-- **Influences.** -/
theorem chain_tv (m : Nat) (j : Nat) (s s' : List Bool) (h : Df j s s') (i : Nat) : TV [true, false] (cw m s i) (cw m s' i) (CC j i) := by
  have t := TV_add [true, false] (fun _ => m) (fun _ => m) _ _ 0 _ (TV_rfl _ _ 0) (TV_add _ _ _ _ _ _ _ (one_tv h i) (one_tv h (i + 1)))
  rw [show 0 + (dl j i + dl j (i + 1)) = CC j i from Nat.zero_add _] at t
  exact t

theorem dl_col : ∀ L i, sg (fun j => dl j i) L ≤ 1
  | 0, _ => Nat.zero_le 1
  | L + 1, 0 => Nat.le_of_eq (show 1 + sg (fun _ => 0) L = 1 by rw [sg_zero L])
  | L + 1, i + 1 => Nat.le_trans (Nat.le_of_eq (show 0 + sg (fun j => dl j i) L = sg (fun j => dl j i) L from Nat.zero_add _)) (dl_col L i)

/-- **The Dobrushin constant is 2 for every length.** -/
theorem chain_col (L i : Nat) : sg (fun j => CC j i) L ≤ 2 :=
  Nat.le_trans (Nat.le_of_eq (sg_add (fun j => dl j i) (fun j => dl j (i + 1)) L)) (Nat.add_le_add (dl_col L i) (dl_col L (i + 1)))

theorem mul_pow2 (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [mul_pow2 a b n]; generalize a ^ n = x; generalize b ^ n = y; lib_nat

theorem two_pos : ∀ n, 0 < 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (two_pos n) (Nat.le_trans (Nat.le_add_right _ (2 ^ n)) (Nat.le_of_eq (by
      show 2 ^ n + 2 ^ n = 2 ^ n * 2; generalize 2 ^ n = x; lib_nat)))

/-- **Loss of memory at the rate 1 / (m + 1), for every length.** -/
theorem chain_mix (m L : Nat) (f : List Bool → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (n : Nat) (s s' : List Bool)
    (h1 : s.length = L) (h2 : s'.length = L) :
    (m + 1) ^ n * Pn [true, false] (cw m) L f n s ≤ (m + 1) ^ n * Pn [true, false] (cw m) L f n s' + ((2 * m + 2) ^ L) ^ n * sg d L := by
  have t := dobrushin [true, false] (cw m) L (2 * m + 2) CC (cw_total m) (chain_tv m) 2 (chain_col L) f d hf n s s' h1 h2
  rw [show (2 * m + 2) ^ n = 2 ^ n * (m + 1) ^ n from mul_pow2 2 (m + 1) n, mul_pow2 2 ((2 * m + 2) ^ L) n] at t
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))) (two_pos n)
  · generalize Pn [true, false] (cw m) L f n s = x; generalize 2 ^ n = y; generalize (m + 1) ^ n = z; lib_nat
  · generalize Pn [true, false] (cw m) L f n s' = x; generalize 2 ^ n = y; generalize (m + 1) ^ n = z
    generalize ((2 * m + 2) ^ L) ^ n = q; generalize sg d L = e; lib_nat

/-- The value at the site k as a number. -/
def obs (k : Nat) (s : List Bool) : Nat := eqb (nth s k) true

theorem obs_osc (k : Nat) (j : Nat) (s s' : List Bool) (h : Df j s s') : obs k s ≤ obs k s' + dl j k := by
  match nth_df h k with
  | Or.inl e => exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => eqb x true) e)) (Nat.le_add_right _ _)
  | Or.inr e =>
    rw [e]
    exact Nat.le_trans (show eqb (nth s k) true ≤ 1 by cases nth s k <;> decide) (Nat.le_add_left _ _)

/-- **One site of a chain of any length.** -/
theorem chain_site (m L k n : Nat) (s s' : List Bool) (h1 : s.length = L) (h2 : s'.length = L) :
    (m + 1) ^ n * Pn [true, false] (cw m) L (obs k) n s ≤ (m + 1) ^ n * Pn [true, false] (cw m) L (obs k) n s' + ((2 * m + 2) ^ L) ^ n :=
  Nat.le_trans (chain_mix m L (obs k) (fun j => dl j k) (obs_osc k) n s s' h1 h2)
    (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (dl_col L k)) (Nat.le_of_eq (Nat.mul_one _))))

/-- **Spot check: two sites, m = 1, one step: 12 from (1, 1) and 4 from (0, 0), and 2 · 12 = 2 · 4 + 4^2.** -/
theorem chain_check : Pn [true, false] (cw 1) 2 (obs 0) 1 [true, true] = 12 ∧ Pn [true, false] (cw 1) 2 (obs 0) 1 [false, false] = 4 := by decide

end LibDobChain

#print axioms LibDobChain.TV_add
#print axioms LibDobChain.zsum
#print axioms LibDobChain.TV_rfl
#print axioms LibDobChain.dl_self
#print axioms LibDobChain.nth_df
#print axioms LibDobChain.eqb_tv
#print axioms LibDobChain.cw_total
#print axioms LibDobChain.one_tv
#print axioms LibDobChain.chain_tv
#print axioms LibDobChain.dl_col
#print axioms LibDobChain.chain_col
#print axioms LibDobChain.mul_pow2
#print axioms LibDobChain.two_pos
#print axioms LibDobChain.chain_mix
#print axioms LibDobChain.obs_osc
#print axioms LibDobChain.chain_site
#print axioms LibDobChain.chain_check
