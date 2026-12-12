/-
  ym/GroupAverage — T45, cycle 27: the link integral for a finite (non-abelian) gauge group.

  G finite, listed once each (FiniteRecChain.Complete), ρ : G → matrices over a commutative ring R (entries ρ g i j,
  indices from a list idx), multiplicative: ρ(gh)_ij = Σ_k ρ(g)_ik ρ(h)_kj. The link integral of ρ is the average
  M_ij = Σ_g ρ(g)_ij (unnormalised Haar measure).
    average_invariant   ρ(h) M = M for every h           (reindex g ↦ h g)
    average_idem        M M = |G| M                      (M/|G| is a projection)
    average_zero        if ρ has no nonzero invariant vector, M = 0
  For a gauge group such as the binary icosahedral group 2I ⊂ SU(2) (the Kamiak runs): ∫ dU ρ(U) = 0 for every
  nontrivial irreducible ρ — the rule that kills every link carrying a single nontrivial representation in the
  strong-coupling (character) expansion. CharOrth is the one-dimensional case.

  Lean 4 core only, proofs by hand, no axioms.
-/
import FiniteRecChain

namespace GroupAverage

open YMChain FiniteRecChain

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G) {ι : Type}

def M (els : List G) (ρ : G → ι → ι → R) (i j : ι) : R := sumK Rg (fun g => ρ g i j) els

/-- **Invariance.** -/
theorem average_invariant (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (h : G) (i j : ι) :
    sumK Rg (fun k => Rg.mul (ρ h i k) (M Rg els ρ k j)) idx = M Rg els ρ i j := by
  have e1 : sumK Rg (fun k => Rg.mul (ρ h i k) (M Rg els ρ k j)) idx
      = sumK Rg (fun k => sumK Rg (fun g => Rg.mul (ρ h i k) (ρ g k j)) els) idx :=
    sumK_ext Rg _ _ (fun k => mul_sumK Rg _ _ els) idx
  rw [e1, ← sumK_swap]
  have e2 : sumK Rg (fun g => sumK Rg (fun k => Rg.mul (ρ h i k) (ρ g k j)) idx) els
      = sumK Rg (fun g => ρ (K.mul h g) i j) els :=
    sumK_ext Rg _ _ (fun g => (hom h g i j).symm) els
  rw [e2]
  exact reindex Rg els hc (K.mul h) (K.mul (K.inv h))
    (fun x => by rw [← K.assoc, K.inv_mul, K.one_mul]) (fun y => by rw [← K.assoc, K.mul_inv, K.one_mul])
    (fun g => ρ g i j)

/-- **Idempotence**: `M M = |G| M`. -/
theorem average_idem (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx) (i j : ι) :
    sumK Rg (fun k => Rg.mul (M Rg els ρ i k) (M Rg els ρ k j)) idx = sumK Rg (fun _ => M Rg els ρ i j) els := by
  have e1 : sumK Rg (fun k => Rg.mul (M Rg els ρ i k) (M Rg els ρ k j)) idx
      = sumK Rg (fun k => sumK Rg (fun g => Rg.mul (ρ g i k) (M Rg els ρ k j)) els) idx :=
    sumK_ext Rg _ _ (fun k => by
      show Rg.mul (sumK Rg (fun g => ρ g i k) els) (M Rg els ρ k j) = _
      rw [Rg.mul_comm, mul_sumK]
      exact sumK_ext Rg _ _ (fun g => Rg.mul_comm _ _) els) idx
  rw [e1, ← sumK_swap]
  exact sumK_ext Rg _ _ (fun g => average_invariant Rg K els hc idx ρ hom g i j) els

/-- **No invariant vectors ⇒ the link integral vanishes.** -/
theorem average_zero (els : List G) (hc : Complete Rg els) (idx : List ι) (ρ : G → ι → ι → R)
    (hom : ∀ g h i j, ρ (K.mul g h) i j = sumK Rg (fun k => Rg.mul (ρ g i k) (ρ h k j)) idx)
    (noinv : ∀ c : ι → R, (∀ h i, sumK Rg (fun k => Rg.mul (ρ h i k) (c k)) idx = c i) → ∀ i, c i = Rg.zero)
    (i j : ι) : M Rg els ρ i j = Rg.zero :=
  noinv (fun k => M Rg els ρ k j) (fun h i' => average_invariant Rg K els hc idx ρ hom h i' j) i

end GroupAverage

#print axioms GroupAverage.average_invariant
#print axioms GroupAverage.average_idem
#print axioms GroupAverage.average_zero
