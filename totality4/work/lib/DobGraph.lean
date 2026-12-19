/-
  lib/DobGraph.lean — T46 shared library: coupled sites on any finite graph with any finite set of values, with a rate that
  does not depend on the number of sites (lib/Dobrushin, lib/DobChain).
    The site i has a list nb i of D neighbours.  In one step it takes the value b with weight
      μ(b) + Σ_(k in nb i) κ(s_k, b),    Σ_b μ(b) = M,  Σ_b κ(x, b) = K for every x,
    so the one-site total is W = M + D K.
    gw_total     the one-site total
    gw_tv        the influence of j on i is at most K times the multiplicity of j in nb i
    cnt_col      the influences on one site add up to at most D K, on any graph
    graph_mix    W^n P^n f (s) ≤ W^n P^n f (s') + (D K W^L)^n Σ_j d_j
    graph_site   for a function g ≤ G of the value at one site the last sum is at most G
    graph_check  spot check on a triangle, where the bound is an equality
  The relative rate is D K / (M + D K), which is below 1 as soon as M ≥ 1.  The weights are sums over the neighbours, not
  products as in a Gibbs measure.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobChain

namespace LibDobGraph
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain

variable {X : Type} (l : List X) (x0 : X)

/-- The value at a site; x0 beyond the end. -/
def nthD : List X → Nat → X
  | [], _ => x0
  | a :: c, i => match i with
    | 0 => a
    | i + 1 => nthD c i

theorem nthD_df {j : Nat} {s s' : List X} (h : Df j s s') : ∀ i, nthD x0 s i = nthD x0 s' i ∨ dl j i = 1 := by
  induction h with
  | here a b c => exact fun i => match i with
    | 0 => Or.inr rfl
    | _ + 1 => Or.inl rfl
  | there a h ih => exact fun i => match i with
    | 0 => Or.inl rfl
    | i + 1 => ih i

variable (μ : X → Nat) (κ : X → X → Nat) (nb : Nat → List Nat) (M K D : Nat)

/-- The weight coming from a list of neighbours. -/
def nw (s : List X) : List Nat → X → Nat
  | [], _ => 0
  | k :: t, b => κ (nthD x0 s k) b + nw s t b

/-- The one-site weight. -/
def gw (s : List X) (i : Nat) (b : X) : Nat := μ b + nw x0 κ s (nb i) b

/-- Multiplicity of j in a list. -/
def cnt (j : Nat) : List Nat → Nat
  | [] => 0
  | k :: t => dl j k + cnt j t

theorem nw_total (hκ : ∀ x, sum natS (κ x) l = K) (s : List X) : ∀ t, sum natS (nw x0 κ s t) l = t.length * K
  | [] => (zsum l).trans (Nat.zero_mul K).symm
  | k :: t => by
    refine (sum_add natS (κ (nthD x0 s k)) (nw x0 κ s t) l).trans ?_
    rw [hκ, nw_total hκ s t]
    show K + t.length * K = (t.length + 1) * K
    generalize t.length = a; lib_nat

theorem gw_total (hμ : sum natS μ l = M) (hκ : ∀ x, sum natS (κ x) l = K) (hD : ∀ i, (nb i).length = D) (s : List X) (i : Nat) :
    sum natS (gw x0 μ κ nb s i) l = M + D * K := by
  refine (sum_add natS μ (nw x0 κ s (nb i)) l).trans ?_
  rw [hμ, nw_total l x0 κ K hκ s (nb i), hD i]; rfl

theorem one_tvD (hκ : ∀ x, sum natS (κ x) l = K) {j : Nat} {s s' : List X} (h : Df j s s') (k : Nat) :
    TV l (κ (nthD x0 s k)) (κ (nthD x0 s' k)) (K * dl j k) :=
  match nthD_df x0 h k with
  | Or.inl e => by rw [e]; exact TV_rfl _ _ _
  | Or.inr e => ⟨fun _ => 0, _, _, K, fun _ => (Nat.zero_add _).symm, fun _ => (Nat.zero_add _).symm, hκ _, hκ _,
      by rw [e]; exact Nat.le_of_eq (Nat.mul_one K).symm⟩

theorem nw_tv (hκ : ∀ x, sum natS (κ x) l = K) {j : Nat} {s s' : List X} (h : Df j s s') :
    ∀ t, TV l (nw x0 κ s t) (nw x0 κ s' t) (K * cnt j t)
  | [] => TV_rfl _ _ _
  | k :: t => by
    have q := TV_add l _ _ _ _ _ _ (one_tvD l x0 κ K hκ h k) (nw_tv hκ h t)
    rw [← Nat.left_distrib] at q
    exact q

/-- **Influences.** -/
theorem gw_tv (hκ : ∀ x, sum natS (κ x) l = K) (j : Nat) (s s' : List X) (h : Df j s s') (i : Nat) :
    TV l (gw x0 μ κ nb s i) (gw x0 μ κ nb s' i) (K * cnt j (nb i)) := by
  have q := TV_add l μ μ _ _ 0 _ (TV_rfl l μ 0) (nw_tv l x0 κ K hκ h (nb i))
  rw [Nat.zero_add] at q
  exact q

theorem cnt_sum (L : Nat) : ∀ t : List Nat, sg (fun j => cnt j t) L ≤ t.length
  | [] => Nat.le_of_eq (sg_zero L)
  | k :: t => Nat.le_trans (Nat.le_of_eq (sg_add (fun j => dl j k) (fun j => cnt j t) L))
      (Nat.le_trans (Nat.add_le_add (dl_col L k) (cnt_sum L t)) (Nat.le_of_eq (Nat.add_comm 1 t.length)))

/-- **The Dobrushin constant of any graph with D neighbours at each site.** -/
theorem cnt_col (hD : ∀ i, (nb i).length = D) (L i : Nat) : sg (fun j => K * cnt j (nb i)) L ≤ D * K := by
  rw [sg_mul K (fun j => cnt j (nb i)) L]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl K) (cnt_sum L (nb i))) (Nat.le_of_eq ?_)
  rw [hD i]; lib_nat

/-- **Loss of memory on any graph, at the rate D K / (M + D K) for every number of sites.** -/
theorem graph_mix (hμ : sum natS μ l = M) (hκ : ∀ x, sum natS (κ x) l = K) (hD : ∀ i, (nb i).length = D) (L : Nat)
    (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (n : Nat) (s s' : List X)
    (h1 : s.length = L) (h2 : s'.length = L) :
    (M + D * K) ^ n * Pn l (gw x0 μ κ nb) L f n s
      ≤ (M + D * K) ^ n * Pn l (gw x0 μ κ nb) L f n s' + (D * K * (M + D * K) ^ L) ^ n * sg d L :=
  dobrushin l (gw x0 μ κ nb) L (M + D * K) (fun j i => K * cnt j (nb i)) (gw_total l x0 μ κ nb M K D hμ hκ hD)
    (gw_tv l x0 μ κ nb K hκ) (D * K) (cnt_col nb K D hD L) f d hf n s s' h1 h2

theorem site_osc (g : X → Nat) (G : Nat) (hg : ∀ x, g x ≤ G) (k j : Nat) (s s' : List X) (h : Df j s s') :
    g (nthD x0 s k) ≤ g (nthD x0 s' k) + G * dl j k := by
  match nthD_df x0 h k with
  | Or.inl e => rw [e]; exact Nat.le_add_right _ _
  | Or.inr e => rw [e]; exact Nat.le_trans (hg _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one G).symm) (Nat.le_add_left _ _))

/-- **Functions of one site.** -/
theorem graph_site (hμ : sum natS μ l = M) (hκ : ∀ x, sum natS (κ x) l = K) (hD : ∀ i, (nb i).length = D) (L : Nat)
    (g : X → Nat) (G : Nat) (hg : ∀ x, g x ≤ G) (k n : Nat) (s s' : List X) (h1 : s.length = L) (h2 : s'.length = L) :
    (M + D * K) ^ n * Pn l (gw x0 μ κ nb) L (fun s => g (nthD x0 s k)) n s
      ≤ (M + D * K) ^ n * Pn l (gw x0 μ κ nb) L (fun s => g (nthD x0 s k)) n s' + (D * K * (M + D * K) ^ L) ^ n * G := by
  refine Nat.le_trans (graph_mix l x0 μ κ nb M K D hμ hκ hD L _ (fun j => G * dl j k) (site_osc x0 g G hg k) n s s' h1 h2)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _) ?_))
  rw [sg_mul G (fun j => dl j k) L]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl G) (dl_col L k)) (Nat.le_of_eq (Nat.mul_one G))

/-- **Spot check: a triangle with two values, μ = 1 and κ the identity (M = 2, K = 1, D = 2, W = 4), one step: 48 and 16,
and 4 · 48 = 4 · 16 + 2 · 4^3.** -/
theorem graph_check :
    Pn [true, false] (gw false (fun _ => 1) eqb (fun i => [(i + 1) % 3, (i + 2) % 3])) 3 (fun s => eqb (nthD false s 0) true) 1 [true, true, true] = 48 ∧
    Pn [true, false] (gw false (fun _ => 1) eqb (fun i => [(i + 1) % 3, (i + 2) % 3])) 3 (fun s => eqb (nthD false s 0) true) 1 [false, false, false] = 16 ∧
    4 * 48 = 4 * 16 + 2 * 4 ^ 3 := by decide

end LibDobGraph

#print axioms LibDobGraph.nthD_df
#print axioms LibDobGraph.nw_total
#print axioms LibDobGraph.gw_total
#print axioms LibDobGraph.one_tvD
#print axioms LibDobGraph.nw_tv
#print axioms LibDobGraph.gw_tv
#print axioms LibDobGraph.cnt_sum
#print axioms LibDobGraph.cnt_col
#print axioms LibDobGraph.graph_mix
#print axioms LibDobGraph.site_osc
#print axioms LibDobGraph.graph_site
#print axioms LibDobGraph.graph_check
