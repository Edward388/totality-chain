/-
  ym/OpenInv — T27, cycle 98: the open-link rule for a link traversed backwards, ρ(U⁻¹).
  On a complete list of group elements g ↦ g⁻¹ is a bijection (YMChain.inv_inv), so Σ_g tr(ρ(g⁻¹)B)·c = Σ_g tr(ρ(g)B)·c = 0:
      open_link_inv, cfg_open_link_inv_at
  and, with TraceCyc.plaquette_front, a plaquette factor containing the k-th link once as ρ(g⁻¹) in any of the four positions makes
  the configuration sum vanish (plaq_inv_1 … plaq_inv_4). With PlaqOpen: every plaquette factor with a link of multiplicity one,
  in either orientation, averages to zero.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqOpen

namespace OpenInv

open YMChain FiniteRecChain GroupAverage OpenLinkG OpenLinkCfg TraceCyc

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

theorem open_link_inv (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (B : ι → ι → R) (c : R) : sumK Rg (fun g => Rg.mul (trB Rg idx (ρ (K.inv g)) B) c) els = Rg.zero :=
  (reindex Rg els hc K.inv K.inv (fun x => inv_inv K x) (fun y => inv_inv K y) (fun g => Rg.mul (trB Rg idx (ρ g) B) c)).trans
    (open_link_mul Rg K els hc idx ρ hom noinv B c)

theorem cfg_open_link_inv_at (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (B : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (ρ (K.inv g)) (B c)) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero := by
  rw [sum_cfg_at Rg F els k L hk, sumK_swap Rg _ (words els L) els]
  rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun c => by
    rw [sumK_ext Rg _ (fun g => Rg.mul (trB Rg idx (ρ (K.inv g)) (B c)) (Rr c)) (fun g => hF g c)]
    exact open_link_inv Rg K els hc idx ρ hom noinv (B c) (Rr c))]
  exact sumK_zero'' Rg _

/-- Backward open link in position 1 of the plaquette. -/
theorem plaq_inv_1 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (B C D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (ρ (K.inv g)) (mmul Rg idx (B c) (mmul Rg idx (C c) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_inv_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (B c) (mmul Rg idx (C c) (D c))) Rr
    hF

/-- Backward open link in position 2 of the plaquette. -/
theorem plaq_inv_2 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A C D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (ρ (K.inv g)) (mmul Rg idx (C c) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_inv_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (C c) (mmul Rg idx (D c) (A c))) Rr
    (fun g c => by rw [hF, plaquette_front])

/-- Backward open link in position 3 of the plaquette. -/
theorem plaq_inv_3 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A B D : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (B c) (mmul Rg idx (ρ (K.inv g)) (D c)))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_inv_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (D c) (mmul Rg idx (A c) (B c))) Rr
    (fun g c => by rw [hF, plaquette_front, plaquette_front])

/-- Backward open link in position 4 of the plaquette. -/
theorem plaq_inv_4 (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (k L : Nat) (hk : k ≤ L) (F : List G → R) (A B C : List G → ι → ι → R) (Rr : List G → R)
    (hF : ∀ g c, F (insertAt k g c) = Rg.mul (trB Rg idx (A c) (mmul Rg idx (B c) (mmul Rg idx (C c) (ρ (K.inv g))))) (Rr c)) :
    sumK Rg F (words els (L + 1)) = Rg.zero :=
  cfg_open_link_inv_at Rg K els hc idx ρ hom noinv k L hk F (fun c => mmul Rg idx (A c) (mmul Rg idx (B c) (C c))) Rr
    (fun g c => by rw [hF, plaquette_front, plaquette_front, plaquette_front])

end OpenInv

#print axioms OpenInv.open_link_inv
#print axioms OpenInv.cfg_open_link_inv_at
#print axioms OpenInv.plaq_inv_1
#print axioms OpenInv.plaq_inv_2
#print axioms OpenInv.plaq_inv_3
#print axioms OpenInv.plaq_inv_4
