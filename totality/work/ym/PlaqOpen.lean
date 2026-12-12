/-
  ym/PlaqOpen — T27, cycle 97: a plaquette character with an open link in any position averages to zero.
  A plaquette character is tr(ρ(U₁)·(ρ(U₂)·(ρ(U₃)·ρ(U₄)))) (TraceCyc.mmul, products of representation matrices). If the k-th
  link of the configuration occurs only once, in position 1, 2, 3 or 4 of one plaquette factor, and ρ has no invariant vector,
  the configuration sum vanishes:
      plaq_open_1 … plaq_open_4   (the factor is rotated to tr(ρ(g)·B) by TraceCyc.plaquette_front and OpenLinkCfg.cfg_open_link_at applies)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TraceCyc

namespace PlaqOpen

open YMChain FiniteRecChain GroupAverage OpenLinkG OpenLinkCfg TraceCyc

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

/-- Open link in position 1 of the plaquette. -/
theorem plaq_open_1 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (B C D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (ρ g) (mmul Rg idx (B c) (mmul Rg idx (C c) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (B c) (mmul Rg idx (C c) (D c))) Rr hF

/-- Open link in position 2 of the plaquette. -/
theorem plaq_open_2 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A C D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (ρ g) (mmul Rg idx (C c) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (C c) (mmul Rg idx (D c) (A c))) Rr
    (fun g c => by rw [hF, plaquette_front])

/-- Open link in position 3 of the plaquette. -/
theorem plaq_open_3 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A B D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (B c) (mmul Rg idx (ρ g) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (D c) (mmul Rg idx (A c) (B c))) Rr
    (fun g c => by rw [hF, plaquette_front, plaquette_front])

/-- Open link in position 4 of the plaquette. -/
theorem plaq_open_4 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A B C : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (B c) (mmul Rg idx (C c) (ρ g)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (A c) (mmul Rg idx (B c) (C c))) Rr
    (fun g c => by rw [hF, plaquette_front, plaquette_front, plaquette_front])

end PlaqOpen

#print axioms PlaqOpen.plaq_open_1
#print axioms PlaqOpen.plaq_open_2
#print axioms PlaqOpen.plaq_open_3
#print axioms PlaqOpen.plaq_open_4
