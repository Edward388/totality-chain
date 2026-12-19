/-
  lib/DobCov.lean — T46 shared library: the Dobrushin comparison of two weights that differ in balance at a few sites, and
  the bound for correlations (lib/DobScan, lib/DobEq).  All weights are natural numbers; L = N + 1 sites.
    f            an observable whose oscillation at j is d_j
    u            a profile with  W d_j + Σ_i C j i u_i ≤ W u_j  for j < L
    π            a weight in detailed balance at every site, of total Z
    ρ            a weight in detailed balance at every site i with κ_i = 0, of total Z'
    T_bd         the oscillations summed over all times are bounded by u
    err          one update changes the ρ-average only through the sites with κ ≠ 0
    cmp_up, cmp_lo   Z Σ ρ f and Z' Σ π f differ by at most Z Z' Σ_(i < L) κ_i u_i
    cov_up, cov_lo   for ρ = π g, g not depending on the sites with κ = 0:
                 Z Σ π g f and (Σ π g)(Σ π f) differ by at most Z (Σ π g) Σ_i κ_i u_i
  The bound does not contain the number of sites; a profile u that decays with the distance from the support of f gives decay
  of correlations.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobPair

namespace LibDobCov
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobEq LibDobPair

/-! ## Oscillations summed over time -/

section Osc
variable (W : Nat) (C : Nat → Nat → Nat) (N : Nat)

theorem ds_lin (c : Nat) (x y : Nat → Nat) (L j : Nat) : ds W C L (fun i => c * x i + y i) j = c * ds W C L x j + ds W C L y j := by
  show sg (fun i => W * ((c * x j + y j) * (1 - dl j i)) + C j i * (c * x i + y i)) L = _
  rw [sg_ext _ (fun i => c * (W * (x j * (1 - dl j i)) + C j i * x i) + (W * (y j * (1 - dl j i)) + C j i * y i)) (fun i => by
    generalize 1 - dl j i = q; generalize C j i = r; generalize x j = a; generalize y j = b; generalize x i = a'; generalize y i = b'; lib_nat) L, sg_add, sg_mul]
  rfl

theorem ds_zero (L j : Nat) : ds W C L (fun _ => 0) j = 0 := by
  show sg (fun i => W * (0 * (1 - dl j i)) + C j i * 0) L = 0
  rw [sg_ext _ (fun _ => 0) (fun i => by generalize 1 - dl j i = q; lib_nat) L]
  exact sg_zero L

theorem ds_val (d : Nat → Nat) (j : Nat) (hj : j < N + 1) : ds W C (N + 1) d j = N * W * d j + sg (fun i => C j i * d i) (N + 1) := by
  refine (sg_add (fun i => W * (d j * (1 - dl j i))) (fun i => C j i * d i) (N + 1)).trans (congrArg (· + sg (fun i => C j i * d i) (N + 1)) ?_)
  refine ((sg_ext _ (fun i => W * d j * (1 - dl j i)) (fun i => by generalize 1 - dl j i = x; lib_nat) _).trans (sg_mul (W * d j) _ _)).trans ?_
  have q : sg (fun i => 1 - dl j i) (N + 1) = N := Nat.succ.inj (nd_sum (N + 1) j hj)
  rw [q]; lib_nat

/-- Oscillations summed over the first n times, with the weight of the remaining steps. -/
def Tn (d : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | n + 1 => fun j => (N + 1) * W * Tn d n j + dsn W C (N + 1) d n j

theorem T_alt (d : Nat → Nat) : ∀ n j, Tn W C N d (n + 1) j = ((N + 1) * W) ^ n * d j + ds W C (N + 1) (Tn W C N d n) j
  | 0, j => by
    show (N + 1) * W * 0 + d j = 1 * d j + ds W C (N + 1) (fun _ => 0) j
    rw [ds_zero]; lib_nat
  | n + 1, j => by
    show (N + 1) * W * Tn W C N d (n + 1) j + ds W C (N + 1) (dsn W C (N + 1) d n) j
      = ((N + 1) * W) ^ n * ((N + 1) * W) * d j + ds W C (N + 1) (fun i => (N + 1) * W * Tn W C N d n i + dsn W C (N + 1) d n i) j
    rw [ds_lin, T_alt d n j]
    generalize ((N + 1) * W) ^ n = x; generalize ds W C (N + 1) (Tn W C N d n) j = y; generalize ds W C (N + 1) (dsn W C (N + 1) d n) j = z; lib_nat

variable (d u : Nat → Nat) (hu : ∀ j, j < N + 1 → W * d j + sg (fun i => C j i * u i) (N + 1) ≤ W * u j)

include hu in
/-- **The profile bounds the oscillations summed over time.** -/
theorem T_bd : ∀ n j, j < N + 1 → W * Tn W C N d n j ≤ ((N + 1) * W) ^ n * u j
  | 0, _, _ => Nat.zero_le _
  | n + 1, j, hj => by
    rw [T_alt, ds_val W C N _ j hj]
    have s1 : W * sg (fun i => C j i * Tn W C N d n i) (N + 1) ≤ ((N + 1) * W) ^ n * sg (fun i => C j i * u i) (N + 1) := by
      rw [← sg_mul, ← sg_mul]
      refine sg_le_lt _ _ _ (fun i hi => ?_)
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (C j i)) (T_bd n i hi)) (Nat.le_of_eq ?_))
      · generalize Tn W C N d n i = x; lib_nat
      · generalize ((N + 1) * W) ^ n = x; lib_nat
    have s2 := Nat.mul_le_mul (Nat.le_refl (N * W)) (T_bd n j hj)
    have s3 := Nat.mul_le_mul (Nat.le_refl (((N + 1) * W) ^ n)) (hu j hj)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add (Nat.le_refl (W * (((N + 1) * W) ^ n * d j))) (Nat.add_le_add s2 s1)) ?_)
    · generalize ((N + 1) * W) ^ n = x; generalize Tn W C N d n j = y; generalize sg (fun i => C j i * Tn W C N d n i) (N + 1) = z; lib_nat
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add (Nat.le_refl (N * W * (((N + 1) * W) ^ n * u j))) s3) (Nat.le_of_eq ?_))
      · generalize ((N + 1) * W) ^ n = x; generalize sg (fun i => C j i * u i) (N + 1) = z; lib_nat
      · show _ = ((N + 1) * W) ^ n * ((N + 1) * W) * u j
        generalize ((N + 1) * W) ^ n = x; lib_nat

end Osc

/-! ## A weight in balance at some sites only -/

variable {X : Type} (l : List X) (x0 : X) (p : List X → Nat → X → Nat) (W : Nat)

/-- Detailed balance at the sites with κ = 0. -/
def BalK (κ : Nat → Nat) (L : Nat) (ρ : List X → Nat) : Prop :=
  ∀ i, i < L → κ i = 0 → ∀ s, s.length = L → ∀ b, ρ s * p s i b = ρ (upd s i b) * p (upd s i b) i (nthD x0 s i)

variable (hW : ∀ s i, sum natS (p s i) l = W)

include hW in
theorem inv_site (L : Nat) (ρ : List X → Nat) (i : Nat) (hi : i < L)
    (hb : ∀ s, s.length = L → ∀ b, ρ s * p s i b = ρ (upd s i b) * p (upd s i b) i (nthD x0 s i)) (f : List X → Nat) :
    sum natS (fun s => ρ s * Us l p i f s) (cfg l L) = W * sum natS (fun s => ρ s * f s) (cfg l L) := by
  have e1 : ∀ s, s.length = L → ρ s * Us l p i f s
      = sum natS (fun b => ρ (upd s i b) * p (upd s i b) i (nthD x0 s i) * f (upd s i b)) l := fun s q =>
    (mul_sum natS (ρ s) (fun b => p s i b * f (upd s i b)) l).trans (sum_ext natS _ _ (fun b => by
      show ρ s * (p s i b * f (upd s i b)) = _
      rw [← hb s q b]; exact (natS.mul_assoc _ _ _).symm) l)
  rw [sum_eq_cfg l L _ _ e1, ← swap_site l x0 L i hi (fun t x => ρ t * p t i x * f t)]
  refine (sum_ext natS _ (fun s => W * (ρ s * f s)) (fun s => ?_) _).trans (mul_sum natS W _ _).symm
  refine (sum_ext natS (fun b => ρ s * p s i b * f s) (fun b => ρ s * f s * p s i b) (fun b => by
    show ρ s * p s i b * f s = ρ s * f s * p s i b
    generalize ρ s = x; generalize p s i b = y; generalize f s = z; lib_nat) l).trans ?_
  refine (mul_sum natS (ρ s * f s) (p s i) l).symm.trans ?_
  rw [hW]; exact Nat.mul_comm _ _

include x0 hW in
/-- One update moves a value by at most the oscillation at that site. -/
theorem us_near (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (i : Nat) (s : List X) :
    Us l p i f s ≤ W * f s + W * d i ∧ W * f s ≤ Us l p i f s + W * d i := by
  have c : ∀ x : Nat, sum natS (fun b => p s i b * x) l = W * x := fun x => (sum_mul natS x (p s i) l).symm.trans (by rw [hW]; rfl)
  have two : ∀ b b', f (upd s i b) ≤ f (upd s i b') + d i := fun b b' => by
    cases upd_two b b' s i with
    | inl q => rw [q]; exact Nat.le_add_right _ _
    | inr q => exact hf i _ _ q
  constructor
  · rw [← Nat.left_distrib, ← c]
    exact sum_le _ _ (fun b => Nat.mul_le_mul (Nat.le_refl _) (by have q := two b (nthD x0 s i); rw [upd_self] at q; exact q)) l
  · rw [← c, ← c]
    refine Nat.le_trans (sum_le _ (fun b => p s i b * f (upd s i b) + p s i b * d i) (fun b => ?_) l) (Nat.le_of_eq (sum_add natS _ _ l))
    rw [← Nat.left_distrib]
    exact Nat.mul_le_mul (Nat.le_refl _) (by have q := two (nthD x0 s i) b; rw [upd_self] at q; exact q)

variable (κ : Nat → Nat) (N : Nat) (ρ : List X → Nat) (hρ : BalK x0 p κ (N + 1) ρ)

include hW hρ in
/-- **One step, weight ρ.** -/
theorem err (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) :
    sum natS (fun s => ρ s * Sc l p (N + 1) f s) (cfg l (N + 1)) ≤ (N + 1) * W * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
        + W * sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * d i) (N + 1) ∧
    (N + 1) * W * sum natS (fun s => ρ s * f s) (cfg l (N + 1)) ≤ sum natS (fun s => ρ s * Sc l p (N + 1) f s) (cfg l (N + 1))
        + W * sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * d i) (N + 1) := by
  have e0 : sum natS (fun s => ρ s * Sc l p (N + 1) f s) (cfg l (N + 1)) = sg (fun i => sum natS (fun s => ρ s * Us l p i f s) (cfg l (N + 1))) (N + 1) := by
    rw [sum_ext natS (fun s => ρ s * Sc l p (N + 1) f s) (fun s => sg (fun i => ρ s * Us l p i f s) (N + 1)) (fun s => (sg_mul (ρ s) _ _).symm) _]
    exact sum_sg (fun i s => ρ s * Us l p i f s) (cfg l (N + 1)) (N + 1)
  have e1 : (N + 1) * W * sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = sg (fun _ => W * sum natS (fun s => ρ s * f s) (cfg l (N + 1))) (N + 1) := by
    rw [sg_const]; generalize sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = x; lib_nat
  have e2 : W * sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * d i) (N + 1) = sg (fun i => κ i * (sum natS ρ (cfg l (N + 1)) * (W * d i))) (N + 1) := by
    rw [← sg_mul]; exact sg_ext _ _ (fun i => by generalize sum natS ρ (cfg l (N + 1)) = x; lib_nat) _
  have one : ∀ k x : Nat, x ≤ (k + 1) * x := fun k x => Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl x))
  have c1 : sum natS (fun s => ρ s * (W * f s)) (cfg l (N + 1)) = W * sum natS (fun s => ρ s * f s) (cfg l (N + 1)) :=
    (sum_ext natS _ (fun s => W * (ρ s * f s)) (fun s => by generalize ρ s = x; generalize f s = y; lib_nat) _).trans (c_sum W _ _)
  rw [e0, e1, e2]
  constructor
  · rw [← sg_add]
    refine sg_le_lt _ _ _ (fun i hi => ?_)
    cases hk : κ i with
    | zero => exact Nat.le_trans (Nat.le_of_eq (inv_site l x0 p W hW (N + 1) ρ i hi (hρ i hi hk) f)) (Nat.le_add_right _ _)
    | succ k =>
      refine Nat.le_trans ?_ (Nat.add_le_add (Nat.le_refl _) (one k _))
      rw [← c1, ← sum_split ρ (fun s => W * f s) (W * d i)]
      exact sum_le _ _ (fun s => Nat.mul_le_mul (Nat.le_refl (ρ s)) (us_near l x0 p W hW f d hf i s).1) _
  · rw [← sg_add]
    refine sg_le_lt _ _ _ (fun i hi => ?_)
    cases hk : κ i with
    | zero => exact Nat.le_trans (Nat.le_of_eq (inv_site l x0 p W hW (N + 1) ρ i hi (hρ i hi hk) f).symm) (Nat.le_add_right _ _)
    | succ k =>
      refine Nat.le_trans ?_ (Nat.add_le_add (Nat.le_refl _) (one k _))
      rw [← c1, ← sum_split ρ (fun s => Us l p i f s) (W * d i)]
      exact sum_le _ _ (fun s => Nat.mul_le_mul (Nat.le_refl (ρ s)) (us_near l x0 p W hW f d hf i s).2) _

section Cmp
variable (C : Nat → Nat → Nat) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))
  (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)

include hW hC hf hρ in
/-- **n steps, weight ρ.** -/
theorem err_n : ∀ n,
    sum natS (fun s => ρ s * Sn l p (N + 1) f n s) (cfg l (N + 1)) ≤ ((N + 1) * W) ^ n * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
        + W * sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * Tn W C N d n i) (N + 1) ∧
    ((N + 1) * W) ^ n * sum natS (fun s => ρ s * f s) (cfg l (N + 1)) ≤ sum natS (fun s => ρ s * Sn l p (N + 1) f n s) (cfg l (N + 1))
        + W * sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * Tn W C N d n i) (N + 1)
  | 0 => ⟨Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_add_right _ _), Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) (Nat.le_add_right _ _)⟩
  | n + 1 => by
    have ih := err_n n
    have st := err l x0 p W hW κ N ρ hρ (Sn l p (N + 1) f n) (dsn W C (N + 1) d n) (sn_osc l p W C (N + 1) hW hC f d hf n)
    have e : sg (fun i => κ i * Tn W C N d (n + 1) i) (N + 1)
        = (N + 1) * W * sg (fun i => κ i * Tn W C N d n i) (N + 1) + sg (fun i => κ i * dsn W C (N + 1) d n i) (N + 1) := by
      rw [← sg_mul, ← sg_add]
      exact sg_ext _ _ (fun i => by
        show κ i * ((N + 1) * W * Tn W C N d n i + dsn W C (N + 1) d n i) = _
        generalize Tn W C N d n i = x; generalize dsn W C (N + 1) d n i = y; generalize κ i = z; lib_nat) _
    rw [e]
    show sum natS (fun s => ρ s * Sc l p (N + 1) (Sn l p (N + 1) f n) s) (cfg l (N + 1)) ≤ ((N + 1) * W) ^ n * ((N + 1) * W) * _ + _ ∧
      ((N + 1) * W) ^ n * ((N + 1) * W) * _ ≤ sum natS (fun s => ρ s * Sc l p (N + 1) (Sn l p (N + 1) f n) s) (cfg l (N + 1)) + _
    generalize sum natS (fun s => ρ s * Sc l p (N + 1) (Sn l p (N + 1) f n) s) (cfg l (N + 1)) = A' at st
    generalize sum natS (fun s => ρ s * Sn l p (N + 1) f n s) (cfg l (N + 1)) = A at st ih
    generalize sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = B at ih
    generalize sg (fun i => κ i * Tn W C N d n i) (N + 1) = t at ih
    generalize sg (fun i => κ i * dsn W C (N + 1) d n i) (N + 1) = r at st
    generalize sum natS ρ (cfg l (N + 1)) = z at st ih
    generalize ((N + 1) * W) ^ n = g at ih
    generalize (N + 1) * W = G at st
    constructor
    · refine Nat.le_trans st.1 (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl G) ih.1) (Nat.le_refl _)) (Nat.le_of_eq (by lib_nat)))
    · refine Nat.le_trans (Nat.le_of_eq (show g * G * B = G * (g * B) by lib_nat)) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl G) ih.2) ?_)
      refine Nat.le_trans (Nat.le_of_eq (show G * (A + W * z * t) = G * A + G * (W * z * t) by lib_nat)) ?_
      exact Nat.le_trans (Nat.add_le_add st.2 (Nat.le_refl _)) (Nat.le_of_eq (by lib_nat))

variable (a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (u : Nat → Nat)
  (hu : ∀ j, j < N + 1 → W * d j + sg (fun i => C j i * u i) (N + 1) ≤ W * u j)
  (haW : a < W) (hpos : 0 < N * W + a) (π : List X → Nat) (hb : Bal x0 p (N + 1) π)

include hu in
theorem T_sum (z n : Nat) : W * z * sg (fun i => κ i * Tn W C N d n i) (N + 1) ≤ ((N + 1) * W) ^ n * (z * sg (fun i => κ i * u i) (N + 1)) := by
  have q : W * sg (fun i => κ i * Tn W C N d n i) (N + 1) ≤ ((N + 1) * W) ^ n * sg (fun i => κ i * u i) (N + 1) := by
    rw [← sg_mul, ← sg_mul]
    refine sg_le_lt _ _ _ (fun i hi => ?_)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (κ i)) (T_bd W C N d u hu n i hi)) (Nat.le_of_eq ?_))
    · generalize Tn W C N d n i = x; lib_nat
    · generalize ((N + 1) * W) ^ n = x; lib_nat
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl z) q) (Nat.le_of_eq ?_))
  · generalize sg (fun i => κ i * Tn W C N d n i) (N + 1) = x; lib_nat
  · generalize ((N + 1) * W) ^ n = x; generalize sg (fun i => κ i * u i) (N + 1) = y; lib_nat

theorem lt_G (haW : a < W) : N * W + a < (N + 1) * W := Nat.le_trans (Nat.add_le_add (Nat.le_refl (N * W)) haW) (Nat.le_of_eq (by lib_nat))

include hW hC hf hρ ha hu haW hpos hb in
/-- **Comparison of two weights, from above.** -/
theorem cmp_up : sum natS π (cfg l (N + 1)) * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
    ≤ sum natS ρ (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1))
      + sum natS π (cfg l (N + 1)) * (sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * u i) (N + 1)) := by
  refine no_error ((N + 1) * W) (N * W + a) _ _ (sum natS ρ (cfg l (N + 1)) * (sum natS π (cfg l (N + 1)) * sg d (N + 1))) hpos (lt_G W N a haW) (fun n => ?_)
  have t := sum_le_cfg l (N + 1) _ _ (fun s hs => Nat.mul_le_mul (Nat.le_refl (ρ s)) (eq_up l x0 p W C hW hC N a ha f d hf π hb n s hs))
  rw [sum_c ρ _ (cfg l (N + 1)), sum_ext natS _ (fun s => sum natS π (cfg l (N + 1)) * (ρ s * Sn l p (N + 1) f n s)) (fun s => by
      generalize sum natS π (cfg l (N + 1)) = x; generalize Sn l p (N + 1) f n s = y; generalize ρ s = z; lib_nat) (cfg l (N + 1)), c_sum] at t
  have e := (err_n l x0 p W hW κ N ρ hρ C hC f d hf n).2
  have b := T_sum W κ N C d u hu (sum natS ρ (cfg l (N + 1))) n
  have q := Nat.mul_le_mul (Nat.le_refl (sum natS π (cfg l (N + 1)))) (Nat.le_trans e (Nat.add_le_add (Nat.le_refl _) b))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans q (Nat.le_trans (Nat.le_of_eq (Nat.left_distrib _ _ _)) (Nat.le_trans (Nat.add_le_add t (Nat.le_refl _)) (Nat.le_of_eq ?_))))
  · generalize sum natS π (cfg l (N + 1)) = x; generalize ((N + 1) * W) ^ n = y; generalize sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = z; lib_nat
  · generalize sum natS π (cfg l (N + 1)) = x; generalize ((N + 1) * W) ^ n = y; generalize sum natS ρ (cfg l (N + 1)) = z
    generalize sum natS (fun s => π s * f s) (cfg l (N + 1)) = r; generalize (N * W + a) ^ n = v; generalize sg d (N + 1) = q
    generalize sg (fun i => κ i * u i) (N + 1) = w; lib_nat

include hW hC hf hρ ha hu haW hpos hb in
/-- **Comparison of two weights, from below.** -/
theorem cmp_lo : sum natS ρ (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1))
    ≤ sum natS π (cfg l (N + 1)) * sum natS (fun s => ρ s * f s) (cfg l (N + 1))
      + sum natS π (cfg l (N + 1)) * (sum natS ρ (cfg l (N + 1)) * sg (fun i => κ i * u i) (N + 1)) := by
  refine no_error ((N + 1) * W) (N * W + a) _ _ (sum natS ρ (cfg l (N + 1)) * (sum natS π (cfg l (N + 1)) * sg d (N + 1))) hpos (lt_G W N a haW) (fun n => ?_)
  have t := sum_le_cfg l (N + 1) _ _ (fun s hs => Nat.mul_le_mul (Nat.le_refl (ρ s)) (eq_lo l x0 p W C hW hC N a ha f d hf π hb n s hs))
  rw [sum_c ρ _ (cfg l (N + 1)), sum_split ρ _ _ (cfg l (N + 1)), sum_ext natS (fun s => ρ s * (sum natS π (cfg l (N + 1)) * Sn l p (N + 1) f n s)) (fun s => sum natS π (cfg l (N + 1)) * (ρ s * Sn l p (N + 1) f n s)) (fun s => by
      generalize sum natS π (cfg l (N + 1)) = x; generalize Sn l p (N + 1) f n s = y; generalize ρ s = z; lib_nat) (cfg l (N + 1)), c_sum] at t
  have e := (err_n l x0 p W hW κ N ρ hρ C hC f d hf n).1
  have b := T_sum W κ N C d u hu (sum natS ρ (cfg l (N + 1))) n
  have q := Nat.mul_le_mul (Nat.le_refl (sum natS π (cfg l (N + 1)))) (Nat.le_trans e (Nat.add_le_add (Nat.le_refl _) b))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_trans (Nat.add_le_add q (Nat.le_refl _)) (Nat.le_of_eq ?_)))
  · generalize ((N + 1) * W) ^ n = y; generalize sum natS ρ (cfg l (N + 1)) = z; generalize sum natS (fun s => π s * f s) (cfg l (N + 1)) = r; lib_nat
  · generalize sum natS π (cfg l (N + 1)) = x; generalize ((N + 1) * W) ^ n = y; generalize sum natS ρ (cfg l (N + 1)) = z
    generalize sum natS (fun s => ρ s * f s) (cfg l (N + 1)) = r; generalize (N * W + a) ^ n = v; generalize sg d (N + 1) = q
    generalize sg (fun i => κ i * u i) (N + 1) = w; lib_nat

end Cmp

/-! ## Correlations -/

/-- A factor that does not depend on the sites with κ = 0 keeps the balance there. -/
theorem bal_mul (π g : List X → Nat) (hb : Bal x0 p (N + 1) π) (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) :
    BalK x0 p κ (N + 1) (fun s => π s * g s) := fun i hi hk s hs b => by
  show π s * g s * p s i b = π (upd s i b) * g (upd s i b) * p (upd s i b) i (nthD x0 s i)
  have q := hb i hi s hs b
  rw [hg i hk s b]
  refine Eq.trans (show _ = g s * (π s * p s i b) by generalize π s = x; generalize g s = y; generalize p s i b = z; lib_nat) ?_
  rw [q]
  generalize π (upd s i b) = x; generalize g s = y; generalize p (upd s i b) i (nthD x0 s i) = z; lib_nat

section Cov
variable (C : Nat → Nat → Nat) (hC : ∀ j s s', Df j s s' → ∀ i, TV l (p s i) (p s' i) (C j i))
  (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j)
  (a : Nat) (ha : ∀ i, sg (fun j => C j i) (N + 1) ≤ a) (u : Nat → Nat)
  (hu : ∀ j, j < N + 1 → W * d j + sg (fun i => C j i * u i) (N + 1) ≤ W * u j)
  (haW : a < W) (hpos : 0 < N * W + a) (π g : List X → Nat) (hb : Bal x0 p (N + 1) π) (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s)

include hW hC hf ha hu haW hpos hb hg in
/-- **Correlations, from above.** -/
theorem cov_up : sum natS π (cfg l (N + 1)) * sum natS (fun s => π s * g s * f s) (cfg l (N + 1))
    ≤ sum natS (fun s => π s * g s) (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1))
      + sum natS π (cfg l (N + 1)) * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * sg (fun i => κ i * u i) (N + 1)) :=
  cmp_up l x0 p W hW κ N _ (bal_mul x0 p κ N π g hb hg) C hC f d hf a ha u hu haW hpos π hb

include hW hC hf ha hu haW hpos hb hg in
/-- **Correlations, from below.** -/
theorem cov_lo : sum natS (fun s => π s * g s) (cfg l (N + 1)) * sum natS (fun s => π s * f s) (cfg l (N + 1))
    ≤ sum natS π (cfg l (N + 1)) * sum natS (fun s => π s * g s * f s) (cfg l (N + 1))
      + sum natS π (cfg l (N + 1)) * (sum natS (fun s => π s * g s) (cfg l (N + 1)) * sg (fun i => κ i * u i) (N + 1)) :=
  cmp_lo l x0 p W hW κ N _ (bal_mul x0 p κ N π g hb hg) C hC f d hf a ha u hu haW hpos π hb

end Cov

end LibDobCov

#print axioms LibDobCov.ds_lin
#print axioms LibDobCov.ds_zero
#print axioms LibDobCov.ds_val
#print axioms LibDobCov.T_alt
#print axioms LibDobCov.T_bd
#print axioms LibDobCov.inv_site
#print axioms LibDobCov.us_near
#print axioms LibDobCov.err
#print axioms LibDobCov.err_n
#print axioms LibDobCov.T_sum
#print axioms LibDobCov.lt_G
#print axioms LibDobCov.cmp_up
#print axioms LibDobCov.cmp_lo
#print axioms LibDobCov.bal_mul
#print axioms LibDobCov.cov_up
#print axioms LibDobCov.cov_lo
