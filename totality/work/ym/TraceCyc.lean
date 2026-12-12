/-
  ym/TraceCyc — T27, cycle 96: traces of matrix products (for plaquette characters of a finite non-abelian group).
    mmul             (AB)_ij = Σ_k A_ik B_kj
    trB_comm         tr(AB) = tr(BA)
    trB_mmul         tr((AB)C) = tr(A(BC))
    plaquette_front  tr(A B C D) = tr(B (C D A)): any factor of a plaquette character can be brought to the front, so a link of
                     multiplicity one appears as tr(ρ(U) B') with B' independent of U (the form of OpenLinkCfg.cfg_open_link_at)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.OpenLinkCfg

namespace TraceCyc

open YMChain OpenLinkG

variable {R : Type} (Rg : DetChain.CRing R) {ι : Type}

def mmul (idx : List ι) (A B : ι → ι → R) : ι → ι → R := fun i j => sumK Rg (fun k => Rg.mul (A i k) (B k j)) idx

theorem trB_comm (idx : List ι) (A B : ι → ι → R) : trB Rg idx A B = trB Rg idx B A := by
  show sumK Rg (fun i => sumK Rg (fun j => Rg.mul (A i j) (B j i)) idx) idx = sumK Rg (fun i => sumK Rg (fun j => Rg.mul (B i j) (A j i)) idx) idx
  rw [sumK_swap Rg _ idx idx]
  apply sumK_ext; intro i; apply sumK_ext; intro j
  exact Rg.mul_comm _ _

theorem trB_mmul (idx : List ι) (A B C : ι → ι → R) :
    trB Rg idx (mmul Rg idx A B) C = trB Rg idx A (mmul Rg idx B C) := by
  show sumK Rg (fun i => sumK Rg (fun j => Rg.mul (sumK Rg (fun k => Rg.mul (A i k) (B k j)) idx) (C j i)) idx) idx =
    sumK Rg (fun i => sumK Rg (fun j => Rg.mul (A i j) (sumK Rg (fun k => Rg.mul (B j k) (C k i)) idx)) idx) idx
  apply sumK_ext; intro i
  have l : ∀ j, Rg.mul (sumK Rg (fun k => Rg.mul (A i k) (B k j)) idx) (C j i) = sumK Rg (fun k => Rg.mul (Rg.mul (A i k) (B k j)) (C j i)) idx :=
    fun j => by rw [Rg.mul_comm, mul_sumK]; exact sumK_ext Rg _ _ (fun k => Rg.mul_comm _ _) idx
  have r : ∀ j, Rg.mul (A i j) (sumK Rg (fun k => Rg.mul (B j k) (C k i)) idx) = sumK Rg (fun k => Rg.mul (Rg.mul (A i j) (B j k)) (C k i)) idx :=
    fun j => by rw [mul_sumK]; exact sumK_ext Rg _ _ (fun k => (Rg.mul_assoc _ _ _).symm) idx
  rw [sumK_ext Rg _ _ l, sumK_ext Rg _ _ r, sumK_swap Rg _ idx idx]

theorem trB_congr (idx : List ι) (A X Y : ι → ι → R) (h : ∀ i j, X i j = Y i j) : trB Rg idx A X = trB Rg idx A Y := by
  show sumK Rg (fun i => sumK Rg (fun j => Rg.mul (A i j) (X j i)) idx) idx = sumK Rg (fun i => sumK Rg (fun j => Rg.mul (A i j) (Y j i)) idx) idx
  apply sumK_ext; intro i; apply sumK_ext; intro j; rw [h j i]

theorem mmul_assoc (idx : List ι) (A B C : ι → ι → R) (i j : ι) :
    mmul Rg idx (mmul Rg idx A B) C i j = mmul Rg idx A (mmul Rg idx B C) i j := by
  show sumK Rg (fun k => Rg.mul (sumK Rg (fun l => Rg.mul (A i l) (B l k)) idx) (C k j)) idx =
    sumK Rg (fun l => Rg.mul (A i l) (sumK Rg (fun k => Rg.mul (B l k) (C k j)) idx)) idx
  have l : ∀ k, Rg.mul (sumK Rg (fun l => Rg.mul (A i l) (B l k)) idx) (C k j) = sumK Rg (fun l => Rg.mul (Rg.mul (A i l) (B l k)) (C k j)) idx :=
    fun k => by rw [Rg.mul_comm, mul_sumK]; exact sumK_ext Rg _ _ (fun l => Rg.mul_comm _ _) idx
  have r : ∀ l, Rg.mul (A i l) (sumK Rg (fun k => Rg.mul (B l k) (C k j)) idx) = sumK Rg (fun k => Rg.mul (Rg.mul (A i l) (B l k)) (C k j)) idx :=
    fun l => by rw [mul_sumK]; exact sumK_ext Rg _ _ (fun k => (Rg.mul_assoc _ _ _).symm) idx
  rw [sumK_ext Rg _ _ l, sumK_ext Rg _ _ r, sumK_swap Rg _ idx idx]

/-- **Cyclic rotation of a four-factor trace.** -/
theorem plaquette_front (idx : List ι) (A B C D : ι → ι → R) :
    trB Rg idx A (mmul Rg idx B (mmul Rg idx C D)) = trB Rg idx B (mmul Rg idx C (mmul Rg idx D A)) := by
  rw [trB_comm, trB_mmul]
  exact trB_congr Rg idx B _ _ (fun i j => mmul_assoc Rg idx C D A i j)

end TraceCyc

#print axioms TraceCyc.mmul
#print axioms TraceCyc.trB_comm
#print axioms TraceCyc.trB_mmul
#print axioms TraceCyc.trB_congr
#print axioms TraceCyc.mmul_assoc
#print axioms TraceCyc.plaquette_front
