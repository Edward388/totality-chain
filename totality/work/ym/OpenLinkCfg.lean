/-
  ym/OpenLinkCfg — T27, cycle 94: the open-link rule on the full configuration sum (finite non-abelian G).
  Link configurations of L + 1 links are the words over the group elements (YMChain.words); the configuration sum splits
  through the first link:
      sum_cfg_cons      Σ_{c ∈ words els (L+1)} F c = Σ_{g ∈ els} Σ_{c' ∈ words els L} F (g :: c')
  If the integrand depends on the first link only through one character factor tr(ρ(g) B(c')), and ρ has no invariant
  vector, the whole configuration sum vanishes:
      cfg_open_link     (∀ g c', F (g :: c') = tr(ρ(g) B(c')) · R(c'))  ⇒  Σ_c F c = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.OpenLinkG

namespace OpenLinkCfg

open YMChain FiniteRecChain GroupAverage OpenLinkG

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

omit [DecidableEq G] in
theorem sum_consAll (F : List G → R) (ws : List (List G)) : ∀ els : List G,
    sumK Rg F (consAll els ws) = sumK Rg (fun g => sumK Rg (fun c => F (g :: c)) ws) els
  | [] => rfl
  | g :: els => by
    show sumK Rg F (ws.map (List.cons g) ++ consAll els ws) = Rg.add (sumK Rg (fun c => F (g :: c)) ws) _
    rw [sumK_append, sumK_map, sum_consAll F ws els]

omit [DecidableEq G] in
theorem sum_cfg_cons (F : List G → R) (els : List G) (L : Nat) :
    sumK Rg F (words els (L + 1)) = sumK Rg (fun g => sumK Rg (fun c => F (g :: c)) (words els L)) els :=
  sum_consAll Rg F (words els L) els

/-- **A configuration sum whose first link occurs only in one character factor vanishes.** -/
theorem cfg_open_link (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (L : Nat) (F : List G → R) (B : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (g :: c) = Rg.mul (trB Rg idx (ρ g) (B c)) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero := by
  rw [sum_cfg_cons, sumK_swap Rg _ (words els L) els]
  rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun c => by
    rw [sumK_ext Rg _ (fun g => Rg.mul (trB Rg idx (ρ g) (B c)) (Rr c)) (fun g => hF g c)]
    exact open_link_mul Rg K els hc idx ρ hom noinv (B c) (Rr c))]
  exact sumK_zero'' Rg _

def insertAt : Nat → G → List G → List G
  | 0, g, c => g :: c
  | _ + 1, g, [] => [g]
  | k + 1, g, a :: c => a :: insertAt k g c

omit [DecidableEq G] in
/-- **The configuration sum splits through the k-th link.** -/
theorem sum_cfg_at (F : List G → R) (els : List G) : ∀ (k L : Nat), k ≤ L →
    sumK Rg F (words els (L + 1)) = sumK Rg (fun g => sumK Rg (fun c => F (insertAt k g c)) (words els L)) els
  | 0, L, _ => sum_cfg_cons Rg F els L
  | k + 1, L + 1, h => by
    rw [sum_cfg_cons Rg F els (L + 1)]
    rw [sumK_ext Rg _ (fun a => sumK Rg (fun g => sumK Rg (fun c => F (a :: insertAt k g c)) (words els L)) els)
      (fun a => sum_cfg_at (fun c => F (a :: c)) els k L (Nat.le_of_succ_le_succ h))]
    rw [sumK_swap Rg _ els els]
    apply sumK_ext; intro g
    rw [sum_cfg_cons Rg (fun c => F (insertAt (k + 1) g c)) els L]
    rfl
  | _ + 1, 0, h => nomatch h

/-- **Any link occurring only in one character factor makes the configuration sum vanish.** -/
theorem cfg_open_link_at (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (B : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (ρ g) (B c)) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero := by
  rw [sum_cfg_at Rg F els k L hk, sumK_swap Rg _ (words els L) els]
  rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun c => by
    rw [sumK_ext Rg _ (fun g => Rg.mul (trB Rg idx (ρ g) (B c)) (Rr c)) (fun g => hF g c)]
    exact open_link_mul Rg K els hc idx ρ hom noinv (B c) (Rr c))]
  exact sumK_zero'' Rg _

end OpenLinkCfg

#print axioms OpenLinkCfg.sum_consAll
#print axioms OpenLinkCfg.sum_cfg_cons
#print axioms OpenLinkCfg.cfg_open_link
#print axioms OpenLinkCfg.insertAt
#print axioms OpenLinkCfg.sum_cfg_at
#print axioms OpenLinkCfg.cfg_open_link_at
