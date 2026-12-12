/-
  ym/PolyOpen — T27, cycle 99: a polymer (product of factors) with a link of total multiplicity one has zero expectation.
  F(c) = P(c)·Q(c) where only the plaquette factor P contains the k-th link (once, forward or backward, in any position) and
  the rest Q does not depend on that link (Q(insertAt k g c) = Q'(c)):
      poly_open_fwd, poly_open_bwd     Σ_c F(c) = 0       (PlaqOpen.plaq_open_*, OpenInv.plaq_inv_* with R = Q')
  The forward/backward position-1 forms are stated; positions 2–4 reduce to them by TraceCyc.plaquette_front (as in PlaqOpen).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.OpenInv

namespace PolyOpen

open YMChain FiniteRecChain GroupAverage OpenLinkG OpenLinkCfg TraceCyc

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

/-- **Forward open link in a polymer.** -/
theorem poly_open_fwd (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (P Q : List G → R) (B : List G → ι → ι → R) (Q' : List G → R)
    (hP : ∀ g c, P (insertAt k g c) = trB Rg idx (ρ g) (B c)) (hQ : ∀ g c, Q (insertAt k g c) = Q' c) :
    sumK Rg (fun c => Rg.mul (P c) (Q c)) (words els (L + 1)) = Rg.zero :=
  cfg_open_link_at Rg K els hc idx ρ hom noinv k L hk _ B Q' (fun g c => by rw [hP, hQ])

/-- **Backward open link in a polymer.** -/
theorem poly_open_bwd (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (P Q : List G → R) (B : List G → ι → ι → R) (Q' : List G → R)
    (hP : ∀ g c, P (insertAt k g c) = trB Rg idx (ρ (K.inv g)) (B c)) (hQ : ∀ g c, Q (insertAt k g c) = Q' c) :
    sumK Rg (fun c => Rg.mul (P c) (Q c)) (words els (L + 1)) = Rg.zero :=
  OpenInv.cfg_open_link_inv_at Rg K els hc idx ρ hom noinv k L hk _ B Q' (fun g c => by rw [hP, hQ])

end PolyOpen

#print axioms PolyOpen.poly_open_fwd
#print axioms PolyOpen.poly_open_bwd
