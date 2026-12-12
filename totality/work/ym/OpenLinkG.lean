/-
  ym/OpenLinkG — T27, cycle 93: the open-link rule for a finite non-abelian gauge group (S2b-gap, basic form).
  In the character expansion a plaquette carries χ_ρ(U_1 U_2 U_3 U_4) = tr(ρ(U_1) B) with B = ρ(U_2 U_3 U_4); if a link
  variable U occurs in exactly one plaquette, the link integral of the whole product is
      Σ_U tr(ρ(U) B) · (rest independent of U) = tr(M B) · rest,  M = Σ_U ρ(U),
  and M = 0 when ρ has no nonzero invariant vector (GroupAverage.average_zero). Hence:
    open_link       Σ_g Σ_{i,j} ρ(g)_ij B_ji = 0                     (any B)
    open_link_mul   Σ_g (Σ_{i,j} ρ(g)_ij B_ji) · c = 0               (with a factor c independent of g)
  For G = 2I ⊂ SU(2) and every nontrivial irreducible ρ this is the rule that kills every polymer with a link of
  multiplicity one — the non-abelian replacement of LinkIntegral.open_vanishes (ℤ₂) and LinkIntegralZN (ℤ_N).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.BoxCluster
import ym.GroupAverage

namespace OpenLinkG

open YMChain FiniteRecChain GroupAverage

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

def trB (idx : List ι) (A B : ι → ι → R) : R := sumK Rg (fun i => sumK Rg (fun j => Rg.mul (A i j) (B j i)) idx) idx

theorem sumK_zero'' {A : Type} : ∀ l : List A, sumK Rg (fun _ => Rg.zero) l = Rg.zero
  | [] => rfl
  | _ :: l => by show Rg.add Rg.zero (sumK Rg _ l) = Rg.zero; rw [sumK_zero'' l, Rg.zero_add]

omit [DecidableEq G] in
theorem sum_trB (els : List G) (idx : List ι) (ρ : G → ι → ι → R) (B : ι → ι → R) :
    sumK Rg (fun g => trB Rg idx (ρ g) B) els = trB Rg idx (M Rg els ρ) B := by
  show sumK Rg (fun g => sumK Rg (fun i => sumK Rg (fun j => Rg.mul (ρ g i j) (B j i)) idx) idx) els =
    sumK Rg (fun i => sumK Rg (fun j => Rg.mul (sumK Rg (fun g => ρ g i j) els) (B j i)) idx) idx
  rw [sumK_swap Rg _ idx els]
  apply sumK_ext; intro i
  rw [sumK_swap Rg _ idx els]
  apply sumK_ext; intro j
  rw [Rg.mul_comm, mul_sumK]
  exact sumK_ext Rg _ _ (fun g => Rg.mul_comm _ _) els

/-- **A link occurring in a single plaquette with a representation without invariant vectors integrates to zero.** -/
theorem open_link (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (B : ι → ι → R) : sumK Rg (fun g => trB Rg idx (ρ g) B) els = Rg.zero := by
  rw [sum_trB]
  show sumK Rg (fun i => sumK Rg (fun j => Rg.mul (M Rg els ρ i j) (B j i)) idx) idx = Rg.zero
  rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun i => by
    rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun j => by
      rw [average_zero Rg K els hc idx ρ hom noinv i j, DetChain.zero_mul' Rg]), sumK_zero'' Rg])]
  exact sumK_zero'' Rg idx

theorem open_link_mul (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (B : ι → ι → R) (c : R) : sumK Rg (fun g => Rg.mul (trB Rg idx (ρ g) B) c) els = Rg.zero := by
  rw [sumK_ext Rg _ (fun g => Rg.mul c (trB Rg idx (ρ g) B)) (fun g => Rg.mul_comm _ _), ← mul_sumK,
    open_link Rg K els hc idx ρ hom noinv B, DetChain.mul_zero Rg]

end OpenLinkG

#print axioms OpenLinkG.trB
#print axioms OpenLinkG.sumK_zero''
#print axioms OpenLinkG.sum_trB
#print axioms OpenLinkG.open_link
#print axioms OpenLinkG.open_link_mul
