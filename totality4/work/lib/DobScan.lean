/-
  lib/DobScan.lean — T46 shared library: the Dobrushin contraction for one-site updates (lib/Dobrushin has parallel
  updates).  All weights are natural numbers.
    upd s i b    the state s with the value b at the site i
    Us i f       Σ_b p(s, i, b) f(upd s i b), the update of the site i, of total weight W
    Sc f         Σ_(i < L) Us i f, the update of a uniformly chosen site, of total weight L W
    us_osc       oscillation of Us i f at j: at most W d_j for j ≠ i, plus C j i d_i
    tot_scan     if Σ_j C j i ≤ a for every i, the total oscillation is multiplied by at most N W + a, where L = N + 1
    scan_mix     Sc^n f (s) ≤ Sc^n f (s') + (N W + a)^n Σ_j d_j
                 relative to (L W)^n the rate is 1 - (1 - a / W) / L per update: fixed per sweep of L updates
    scan_check   spot check
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobGibbs

namespace LibDobScan
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs

variable {X : Type} (l : List X)

def upd : List X → Nat → X → List X
  | [], _, _ => []
  | a :: c, i, b => match i with
    | 0 => b :: c
    | i + 1 => a :: upd c i b

theorem upd_len : ∀ (s : List X) (i : Nat) (b : X), (upd s i b).length = s.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: c, i + 1, b => congrArg (· + 1) (upd_len c i b)

/-- Updating two states that differ at j. -/
theorem upd_df {j : Nat} {s s' : List X} (h : Df j s s') (b : X) : ∀ i, (dl j i = 1 ∧ upd s i b = upd s' i b) ∨ (dl j i = 0 ∧ Df j (upd s i b) (upd s' i b)) := by
  induction h with
  | here a a' c => exact fun i => match i with
    | 0 => Or.inl ⟨rfl, rfl⟩
    | i + 1 => Or.inr ⟨rfl, .here a a' (upd c i b)⟩
  | @there a j c d h ih => exact fun i => match i with
    | 0 => Or.inr ⟨rfl, .there b h⟩
    | i + 1 => match ih i with
      | Or.inl q => Or.inl ⟨q.1, congrArg (a :: ·) q.2⟩
      | Or.inr q => Or.inr ⟨q.1, .there a q.2⟩

/-- Two values at the same site. -/
theorem upd_two (b b' : X) : ∀ (s : List X) (i : Nat), upd s i b = upd s i b' ∨ Df i (upd s i b) (upd s i b')
  | [], _ => Or.inl rfl
  | _ :: c, 0 => Or.inr (.here b b' c)
  | a :: c, i + 1 => match upd_two b b' c i with
    | Or.inl q => Or.inl (congrArg (a :: ·) q)
    | Or.inr q => Or.inr (.there a q)

variable (p : List X → Nat → X → Nat) (W : Nat) (C : Nat → Nat → Nat)

/-- The update of the site i. -/
def Us (i : Nat) (f : List X → Nat) (s : List X) : Nat := sum natS (fun b => p s i b * f (upd s i b)) l

section One
variable (hW : ∀ s i, sum natS (p s i) l = W) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))

include hW hC in
/-- **Oscillation after one update.** -/
theorem us_osc (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (i j : Nat) (s s' : List X) (h : Df j s s') :
    Us l p i f s ≤ Us l p i f s' + (W * (d j * (1 - dl j i)) + C j i * d i) := by
  have s1 : ∀ b, f (upd s i b) ≤ f (upd s' i b) + d j * (1 - dl j i) := fun b => by
    cases upd_df h b i with
    | inl q => rw [q.2]; exact Nat.le_add_right _ _
    | inr q => rw [q.1]; exact Nat.le_trans (hf j _ _ q.2) (Nat.le_of_eq (congrArg (_ + ·) (Nat.mul_one (d j)).symm))
  have s2 : Us l p i f s ≤ sum natS (fun b => p s i b * f (upd s' i b)) l + W * (d j * (1 - dl j i)) := by
    refine Nat.le_trans (sum_le _ (fun b => p s i b * f (upd s' i b) + p s i b * (d j * (1 - dl j i))) (fun b =>
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (p s i b)) (s1 b)) (Nat.le_of_eq (Nat.left_distrib _ _ _))) l) (Nat.le_of_eq ?_)
    refine (sum_add natS (fun b => p s i b * f (upd s' i b)) (fun b => p s i b * (d j * (1 - dl j i))) l).trans ?_
    refine congrArg (_ + ·) ((sum_mul natS (d j * (1 - dl j i)) (p s i) l).symm.trans ?_)
    rw [hW]; rfl
  have s3 := tv_avg l (p s i) (p s' i) (fun b => f (upd s' i b)) (C j i) (d i) (hC j s s' h i) (fun b b' => by
    cases upd_two b b' s' i with
    | inl q => show f (upd s' i b) ≤ _; rw [q]; exact Nat.le_add_right _ _
    | inr q => exact hf i _ _ q)
  refine Nat.le_trans s2 (Nat.le_trans (Nat.add_le_add s3 (Nat.le_refl _)) (Nat.le_of_eq ?_))
  show Us l p i f s' + C j i * d i + W * (d j * (1 - dl j i)) = Us l p i f s' + (W * (d j * (1 - dl j i)) + C j i * d i)
  generalize Us l p i f s' = x; generalize W * (d j * (1 - dl j i)) = y; generalize C j i * d i = z; lib_nat

end One

/-! ## The update of a uniformly chosen site -/

variable (L : Nat)

def Sc (f : List X → Nat) (s : List X) : Nat := sg (fun i => Us l p i f s) L

def Sn (f : List X → Nat) : Nat → List X → Nat
  | 0 => f
  | n + 1 => Sc l p L (Sn f n)

/-- The new oscillations. -/
def ds (d : Nat → Nat) (j : Nat) : Nat := sg (fun i => W * (d j * (1 - dl j i)) + C j i * d i) L

def dsn (d : Nat → Nat) : Nat → Nat → Nat
  | 0 => d
  | n + 1 => ds W C L (dsn d n)

section Two
variable (hW : ∀ s i, sum natS (p s i) l = W) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))

include hW hC in
theorem sc_osc (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (j : Nat) (s s' : List X) (h : Df j s s') :
    Sc l p L f s ≤ Sc l p L f s' + ds W C L d j :=
  Nat.le_trans (sg_le _ _ (fun i => us_osc l p W C hW hC f d hf i j s s' h) L) (Nat.le_of_eq (sg_add _ _ L))

include hW hC in
theorem sn_osc (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) :
    ∀ n j s s', Df j s s' → Sn l p L f n s ≤ Sn l p L f n s' + dsn W C L d n j
  | 0 => hf
  | n + 1 => sc_osc l p W C L hW hC (Sn l p L f n) (dsn W C L d n) (sn_osc f d hf n)

end Two

theorem sg_le_lt (f g : Nat → Nat) : ∀ L, (∀ i, i < L → f i ≤ g i) → sg f L ≤ sg g L
  | 0, _ => Nat.le_refl _
  | L + 1, h => Nat.add_le_add (h 0 (Nat.succ_le_succ (Nat.zero_le L)))
      (sg_le_lt (fun i => f (i + 1)) (fun i => g (i + 1)) L (fun i q => h (i + 1) (Nat.succ_le_succ q)))

theorem sg_one : ∀ L, sg (fun _ => 1) L = L
  | 0 => rfl
  | L + 1 => by show 1 + sg (fun _ => 1) L = L + 1; rw [sg_one L, Nat.add_comm]

/-- All sites but one. -/
theorem nd_sum : ∀ L j, j < L → sg (fun i => 1 - dl j i) L + 1 = L
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | L + 1, 0, _ => by
    show 0 + sg (fun _ => 1) L + 1 = L + 1
    rw [sg_one L, Nat.zero_add]
  | L + 1, j + 1, h => by
    show 1 + sg (fun i => 1 - dl j i) L + 1 = L + 1
    rw [Nat.add_comm 1, nd_sum L j (Nat.le_of_succ_le_succ h)]

/-- **Total oscillation after one step.** -/
theorem tot_scan (N a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (d : Nat → Nat) :
    sg (ds W C (N + 1) d) (N + 1) ≤ (N * W + a) * sg d (N + 1) := by
  have e1 : ∀ j, ds W C (N + 1) d j = W * d j * sg (fun i => 1 - dl j i) (N + 1) + sg (fun i => C j i * d i) (N + 1) := fun j =>
    (sg_add (fun i => W * (d j * (1 - dl j i))) (fun i => C j i * d i) (N + 1)).trans (congrArg (· + sg (fun i => C j i * d i) (N + 1))
      ((sg_ext _ (fun i => W * d j * (1 - dl j i)) (fun i => by generalize 1 - dl j i = x; lib_nat) _).trans (sg_mul (W * d j) _ _)))
  have e2 : ∀ j, j < N + 1 → W * d j * sg (fun i => 1 - dl j i) (N + 1) ≤ N * W * d j := fun j h => by
    have q : sg (fun i => 1 - dl j i) (N + 1) = N := Nat.succ.inj (nd_sum (N + 1) j h)
    rw [q]; exact Nat.le_of_eq (by lib_nat)
  have e3 : ∀ i, sg (fun j => C j i * d i) (N + 1) ≤ a * d i := fun i =>
    Nat.le_trans (Nat.le_of_eq ((sg_ext _ (fun j => d i * C j i) (fun j => Nat.mul_comm _ _) _).trans (sg_mul (d i) (fun j => C j i) _)))
      (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (d i)) (ha i)) (Nat.le_of_eq (Nat.mul_comm _ _)))
  rw [sg_ext _ _ e1 (N + 1), sg_add]
  refine Nat.le_trans (Nat.add_le_add (sg_le_lt _ _ _ e2) (Nat.le_trans (Nat.le_of_eq (sg_swap (fun j i => C j i * d i) (N + 1) (N + 1))) (sg_le _ _ e3 _))) (Nat.le_of_eq ?_)
  rw [sg_mul (N * W) d, sg_mul a d]; generalize sg d (N + 1) = x; lib_nat

theorem tot_scan_it (N a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (d : Nat → Nat) :
    ∀ n, sg (dsn W C (N + 1) d n) (N + 1) ≤ (N * W + a) ^ n * sg d (N + 1)
  | 0 => Nat.le_of_eq (Nat.one_mul _).symm
  | n + 1 => by
    show sg (ds W C (N + 1) (dsn W C (N + 1) d n)) (N + 1) ≤ (N * W + a) ^ n * (N * W + a) * sg d (N + 1)
    refine Nat.le_trans (tot_scan W C N a ha _) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (tot_scan_it N a ha d n)) (Nat.le_of_eq ?_))
    generalize (N * W + a) ^ n = x; generalize sg d (N + 1) = y; generalize N * W + a = z; lib_nat

/-- **Loss of memory for one-site updates.** -/
theorem scan_mix (hW : ∀ s i, sum natS (p s i) l = W) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))
    (N a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)
    (n : Nat) (s s' : List X) (h1 : s.length = N + 1) (h2 : s'.length = N + 1) :
    Sn l p (N + 1) f n s ≤ Sn l p (N + 1) f n s' + (N * W + a) ^ n * sg d (N + 1) := by
  have t := tele s s' (Sn l p (N + 1) f n) (dsn W C (N + 1) d n) (h1.trans h2.symm) (sn_osc l p W C (N + 1) hW hC f d hf n)
  rw [h1] at t
  exact Nat.le_trans t (Nat.add_le_add (Nat.le_refl _) (tot_scan_it W C N a ha d n))

/-- **Spot check: the noisy copying chain with two sites, m = 1 (W = 4, a = 2), one update: 7 from (1, 1) and 1 from
(0, 0); the bound is 1 + (4 + 2) · 1.** -/
theorem scan_check : Sn [true, false] (cw 1) 2 (obs 0) 1 [true, true] = 7 ∧ Sn [true, false] (cw 1) 2 (obs 0) 1 [false, false] = 1 ∧
    7 = 1 + (1 * 4 + 2) ^ 1 * 1 := by decide

end LibDobScan

#print axioms LibDobScan.upd_len
#print axioms LibDobScan.upd_df
#print axioms LibDobScan.upd_two
#print axioms LibDobScan.us_osc
#print axioms LibDobScan.sc_osc
#print axioms LibDobScan.sn_osc
#print axioms LibDobScan.sg_le_lt
#print axioms LibDobScan.sg_one
#print axioms LibDobScan.nd_sum
#print axioms LibDobScan.tot_scan
#print axioms LibDobScan.tot_scan_it
#print axioms LibDobScan.scan_mix
#print axioms LibDobScan.scan_check
