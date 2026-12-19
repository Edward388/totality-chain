/-
  lib/DobGibbs.lean — T46 shared library: heat-bath updates with product weights on any finite graph, with a rate that does
  not depend on the number of sites (lib/DobRatio, lib/DobGraph).
    The site i has D distinct neighbours nb i.  All sites are renewed at once; the site i takes the value b with probability
    proportional to Π_(k in nb i) φ(s_k, b), where 1 ≤ φ ≤ F and a φ(x, b) ≤ (a + e) φ(x', b) for all x, x', b.
    pr           the product weight;  pr_ratio  it changes by the factor (a + e) / a at most when one site changes
    pr_sum       1 ≤ Σ_b pr ≤ |X| F^D
    hb           the weight normalised to the common total (a + e)^2 B!, B = |X| F^D
    hb_tv        the influence of a neighbour is at most e (2 a + e) B!
    gibbs_mix    ((a + e)^2)^n P^n f (s) ≤ ((a + e)^2)^n P^n f (s') + (D e (2 a + e) W^L)^n Σ_j d_j
    gibbs_site   the same for a function g ≤ G of the value at one site, with G in place of the last sum
    gibbs_check  spot check of the hypotheses: D = 4, a = 8, e = 1 gives 4 · 17 < 81
  The relative rate D e (2 a + e) / (a + e)^2 is below 1 for weak interactions.  This is the parallel dynamics with
  one-site heat-bath weights; its relation to a Gibbs measure is not treated here.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobGraph
import lib.DobRatio

namespace LibDobGibbs
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio

variable {X : Type} (l : List X) (x0 : X) (φ : X → X → Nat) (nb : Nat → List Nat) (F a e D : Nat)

/-- Product over a list of neighbours. -/
def pr (s : List X) : List Nat → X → Nat
  | [], _ => 1
  | k :: t, b => φ (nthD x0 s k) b * pr s t b

theorem dl_or : ∀ j k, dl j k = 0 ∨ dl j k = 1
  | 0, 0 => Or.inr rfl
  | 0, _ + 1 => Or.inl rfl
  | _ + 1, 0 => Or.inl rfl
  | j + 1, k + 1 => dl_or j k

theorem pr_same {j : Nat} {s s' : List X} (h : Df j s s') (b : X) : ∀ t, cnt j t = 0 → pr x0 φ s t b = pr x0 φ s' t b
  | [], _ => rfl
  | k :: t, hc => by
    have hc' : dl j k + cnt j t = 0 := hc
    have h1 : dl j k = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hc')) (Nat.zero_le _)
    have h2 : cnt j t = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hc')) (Nat.zero_le _)
    show φ (nthD x0 s k) b * pr x0 φ s t b = φ (nthD x0 s' k) b * pr x0 φ s' t b
    rw [pr_same h b t h2]
    cases nthD_df x0 h k with
    | inl q => rw [q]
    | inr q => exact absurd (h1.symm.trans q) (fun z => nomatch z)

/-- **One changed site.** -/
theorem pr_ratio (hφ : ∀ x x' b, a * φ x b ≤ (a + e) * φ x' b) {j : Nat} {s s' : List X} (h : Df j s s') (b : X) :
    ∀ t, cnt j t ≤ 1 → a * pr x0 φ s t b ≤ (a + e) * pr x0 φ s' t b
  | [], _ => Nat.mul_le_mul (Nat.le_add_right a e) (Nat.le_refl 1)
  | k :: t, hc => by
    have hc' : dl j k + cnt j t ≤ 1 := hc
    show a * (φ (nthD x0 s k) b * pr x0 φ s t b) ≤ (a + e) * (φ (nthD x0 s' k) b * pr x0 φ s' t b)
    cases dl_or j k with
    | inl q =>
      rw [q, Nat.zero_add] at hc'
      have i := Nat.mul_le_mul (Nat.le_refl (φ (nthD x0 s' k) b)) (pr_ratio hφ h b t hc')
      have g : nthD x0 s k = nthD x0 s' k := match nthD_df x0 h k with
        | Or.inl g => g
        | Or.inr g => absurd (q.symm.trans g) (fun z => nomatch z)
      rw [g]
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans i (Nat.le_of_eq ?_))
      · generalize pr x0 φ s t b = x; generalize φ (nthD x0 s' k) b = y; lib_nat
      · generalize pr x0 φ s' t b = x; generalize φ (nthD x0 s' k) b = y; lib_nat
    | inr q =>
      rw [q] at hc'
      have z : cnt j t = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (cnt j t) 1)) hc')) (Nat.zero_le _)
      rw [pr_same x0 φ h b t z]
      have i := Nat.mul_le_mul (hφ (nthD x0 s k) (nthD x0 s' k) b) (Nat.le_refl (pr x0 φ s' t b))
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans i (Nat.le_of_eq ?_))
      · generalize pr x0 φ s' t b = x; generalize φ (nthD x0 s k) b = y; lib_nat
      · generalize pr x0 φ s' t b = x; generalize φ (nthD x0 s' k) b = y; lib_nat

theorem pr_pos (h1 : ∀ x b, 1 ≤ φ x b) (s : List X) (b : X) : ∀ t, 1 ≤ pr x0 φ s t b
  | [] => Nat.le_refl 1
  | k :: t => Nat.mul_le_mul (h1 (nthD x0 s k) b) (pr_pos h1 s b t)

theorem pr_le (hF : ∀ x b, φ x b ≤ F) (s : List X) (b : X) : ∀ t, pr x0 φ s t b ≤ F ^ t.length
  | [] => Nat.le_refl 1
  | k :: t => Nat.le_trans (Nat.mul_le_mul (hF (nthD x0 s k) b) (pr_le hF s b t)) (Nat.le_of_eq (Nat.mul_comm _ _))

theorem len_sum (c : Nat) : ∀ l : List X, sum natS (fun _ => c) l = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => by
    show c + sum natS (fun _ => c) l = (l.length + 1) * c
    rw [len_sum c l]; generalize l.length = n; lib_nat

theorem pr_sum_pos (h1 : ∀ x b, 1 ≤ φ x b) (hl : 0 < l.length) (s : List X) (t : List Nat) : 0 < sum natS (pr x0 φ s t) l :=
  Nat.le_trans hl (Nat.le_trans (Nat.le_of_eq ((len_sum 1 l).trans (Nat.mul_one _)).symm) (sum_le _ _ (fun b => pr_pos x0 φ h1 s b t) l))

theorem pr_sum_le (hF : ∀ x b, φ x b ≤ F) (s : List X) (t : List Nat) (ht : t.length = D) : sum natS (pr x0 φ s t) l ≤ l.length * F ^ D := by
  refine Nat.le_trans (sum_le _ (fun _ => F ^ t.length) (fun b => pr_le x0 φ F hF s b t) l) (Nat.le_of_eq ?_)
  rw [len_sum, ht]

/-- The common factorial. -/
def BB : Nat := fac (l.length * F ^ D)

/-- The heat-bath weight, normalised to the common total. -/
def hb (s : List X) (i : Nat) (b : X) : Nat := (a + e) * (a + e) * nrm l (l.length * F ^ D) (pr x0 φ s (nb i)) b

section Main
variable (h1 : ∀ x b, 1 ≤ φ x b) (hF : ∀ x b, φ x b ≤ F) (hl : 0 < l.length) (hD : ∀ i, (nb i).length = D)
  (hn : ∀ j i, cnt j (nb i) ≤ 1) (ha : 0 < a) (hφ : ∀ x x' b, a * φ x b ≤ (a + e) * φ x' b)

include h1 hF hl hD in
theorem hb_total (s : List X) (i : Nat) : sum natS (hb l x0 φ nb F a e D s i) l = (a + e) * (a + e) * BB l F D :=
  (mul_sum natS ((a + e) * (a + e)) _ l).symm.trans (congrArg (((a + e) * (a + e)) * ·)
    (nrm_total l _ _ (pr_sum_pos l x0 φ h1 hl s (nb i)) (pr_sum_le l x0 φ F D hF s (nb i) (hD i))))

theorem Df_symm {j : Nat} {s s' : List X} (h : Df j s s') : Df j s' s := by
  induction h with
  | here a b c => exact .here b a c
  | there a _ ih => exact .there a ih

include h1 hF hl hD hn ha hφ in
/-- **The influence of one site.** -/
theorem hb_tv (j : Nat) (s s' : List X) (h : Df j s s') (i : Nat) :
    TV l (hb l x0 φ nb F a e D s i) (hb l x0 φ nb F a e D s' i) (e * (2 * a + e) * BB l F D * cnt j (nb i)) := by
  match hc : cnt j (nb i), hn j i with
  | 0, _ =>
    have v : ∀ b, pr x0 φ s (nb i) b = pr x0 φ s' (nb i) b := fun b => pr_same x0 φ h b (nb i) hc
    have w : ∀ b, hb l x0 φ nb F a e D s' i b = hb l x0 φ nb F a e D s i b := fun b => by
      show (a + e) * (a + e) * (pr x0 φ s' (nb i) b * cof (l.length * F ^ D) (sum natS (pr x0 φ s' (nb i)) l))
        = (a + e) * (a + e) * (pr x0 φ s (nb i) b * cof (l.length * F ^ D) (sum natS (pr x0 φ s (nb i)) l))
      rw [← v b, ← sum_ext natS _ _ v l]
    exact ⟨_, fun _ => 0, fun _ => 0, 0, fun _ => rfl, fun b => w b, zsum l, zsum l, Nat.zero_le _⟩
  | 1, _ =>
    rw [Nat.mul_one]
    have c1 : cnt j (nb i) ≤ 1 := hn j i
    exact nrm_tv l (l.length * F ^ D) a e ha _ _ (pr_sum_pos l x0 φ h1 hl s (nb i)) (pr_sum_le l x0 φ F D hF s (nb i) (hD i))
      (pr_sum_pos l x0 φ h1 hl s' (nb i)) (pr_sum_le l x0 φ F D hF s' (nb i) (hD i))
      (fun b => pr_ratio x0 φ a e hφ h b (nb i) c1) (fun b => pr_ratio x0 φ a e hφ (Df_symm h) b (nb i) c1)
  | k + 2, p => exact absurd (Nat.le_of_succ_le_succ p) (Nat.not_succ_le_zero k)

theorem pow_pos' (x : Nat) (h : 0 < x) : ∀ n, 0 < x ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pow_pos' x h n) h

include h1 hF hl hD hn ha hφ in
/-- **Loss of memory of the heat-bath dynamics, at a rate that does not depend on the number of sites.** -/
theorem gibbs_mix (L : Nat) (f : List X → Nat) (d : Nat → Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (n : Nat) (s s' : List X)
    (hs : s.length = L) (hs' : s'.length = L) :
    ((a + e) * (a + e)) ^ n * Pn l (hb l x0 φ nb F a e D) L f n s ≤ ((a + e) * (a + e)) ^ n * Pn l (hb l x0 φ nb F a e D) L f n s'
      + (D * (e * (2 * a + e)) * ((a + e) * (a + e) * BB l F D) ^ L) ^ n * sg d L := by
  have t := dobrushin l (hb l x0 φ nb F a e D) L ((a + e) * (a + e) * BB l F D) (fun j i => e * (2 * a + e) * BB l F D * cnt j (nb i))
    (hb_total l x0 φ nb F a e D h1 hF hl hD) (hb_tv l x0 φ nb F a e D h1 hF hl hD hn ha hφ) (D * (e * (2 * a + e) * BB l F D))
    (cnt_col nb (e * (2 * a + e) * BB l F D) D hD L) f d hf n s s' hs hs'
  rw [show D * (e * (2 * a + e) * BB l F D) * ((a + e) * (a + e) * BB l F D) ^ L
      = D * (e * (2 * a + e)) * ((a + e) * (a + e) * BB l F D) ^ L * BB l F D by
        generalize ((a + e) * (a + e) * BB l F D) ^ L = x; generalize BB l F D = y; lib_nat,
    mul_pow2 _ (BB l F D) n, mul_pow2 _ (BB l F D) n] at t
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))) (pow_pos' (BB l F D) (fac_pos _) n)
  · generalize BB l F D ^ n = x; generalize Pn l (hb l x0 φ nb F a e D) L f n s = y; generalize ((a + e) * (a + e)) ^ n = z; lib_nat
  · generalize (D * (e * (2 * a + e)) * ((a + e) * (a + e) * BB l F D) ^ L) ^ n = q
    generalize BB l F D ^ n = x; generalize Pn l (hb l x0 φ nb F a e D) L f n s' = y; generalize ((a + e) * (a + e)) ^ n = z
    generalize sg d L = r; lib_nat

include h1 hF hl hD hn ha hφ in
/-- **Functions of one site.** -/
theorem gibbs_site (L : Nat) (g : X → Nat) (G : Nat) (hg : ∀ x, g x ≤ G) (k n : Nat) (s s' : List X) (hs : s.length = L) (hs' : s'.length = L) :
    ((a + e) * (a + e)) ^ n * Pn l (hb l x0 φ nb F a e D) L (fun s => g (nthD x0 s k)) n s
      ≤ ((a + e) * (a + e)) ^ n * Pn l (hb l x0 φ nb F a e D) L (fun s => g (nthD x0 s k)) n s'
        + (D * (e * (2 * a + e)) * ((a + e) * (a + e) * BB l F D) ^ L) ^ n * G := by
  refine Nat.le_trans (gibbs_mix l x0 φ nb F a e D h1 hF hl hD hn ha hφ L _ (fun j => G * dl j k) (site_osc x0 g G hg k) n s s' hs hs')
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _) ?_))
  rw [sg_mul G (fun j => dl j k) L]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl G) (dl_col L k)) (Nat.le_of_eq (Nat.mul_one G))

end Main

/-- **Spot check: φ = 9 for equal and 8 for different values, so a = 8, e = 1; with D = 4 neighbours the rate is
4 · 17 / 81 < 1.** -/
theorem gibbs_check : (∀ x x' b : Bool, 8 * cond (xor x b) 8 9 ≤ (8 + 1) * cond (xor x' b) 8 9) ∧ 4 * (1 * (2 * 8 + 1)) < (8 + 1) * (8 + 1) := by decide

end LibDobGibbs

#print axioms LibDobGibbs.dl_or
#print axioms LibDobGibbs.pr_same
#print axioms LibDobGibbs.pr_ratio
#print axioms LibDobGibbs.pr_pos
#print axioms LibDobGibbs.pr_le
#print axioms LibDobGibbs.len_sum
#print axioms LibDobGibbs.pr_sum_pos
#print axioms LibDobGibbs.pr_sum_le
#print axioms LibDobGibbs.hb_total
#print axioms LibDobGibbs.Df_symm
#print axioms LibDobGibbs.hb_tv
#print axioms LibDobGibbs.pow_pos'
#print axioms LibDobGibbs.gibbs_mix
#print axioms LibDobGibbs.gibbs_site
#print axioms LibDobGibbs.gibbs_check
