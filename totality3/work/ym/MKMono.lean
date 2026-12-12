/-
  ym/MKMono — T45C-CL1-wk-MK: the Migdal–Kadanoff step is monotone in the coefficient order on nonnegative
  coefficients (scales carried, no normalisation), so a cone is mapped into a cone as soon as its boundary point is:
    prod_mono   0 ≤ b ≤ B, 0 ≤ b' ≤ B' pointwise, N ≥ 0  ⇒
                Σ_{i,j<L} b_i b'_j N_{ijk} ≤ Σ_{i,j<L} B_i B'_j N_{ijk}       (bond moving)
    pow4_mono   0 ≤ c ≤ C ⇒ c⁴ ≤ C⁴                                            (decimation)
  Lean 4 core only, no axioms.
-/
import ym.FusionCone
import ym.GaussMom
import ym.CSGap

namespace MKMono

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **bond moving is monotone** -/
theorem prod_mono (b b' B B' : Nat → R) (N : Nat → Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (B i))
    (hb0' : ∀ j, O.le K.zero (b' j)) (hb' : ∀ j, O.le (b' j) (B' j))
    (hN : ∀ i j, O.le K.zero (N i j)) (L : Nat) :
    O.le (sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j)) (N i j)) L) L)
      (sumR K (fun j => sumR K (fun i => K.mul (K.mul (B i) (B' j)) (N i j)) L) L) := by
  apply FusionCone.sumR_mono K O
  intro j
  apply FusionCone.sumR_mono K O
  intro i
  have p := GaussMom.mul_le2 K O _ _ _ _ (hb0 i) (hb0' j) (hb i) (hb' j)
  exact O.mul_le_mul_right _ _ _ p (hN i j)

/-- **decimation is monotone** -/
theorem pow4_mono (c C : R) (hc : O.le K.zero c) (h : O.le c C) :
    O.le (K.mul (K.mul c c) (K.mul c c)) (K.mul (K.mul C C) (K.mul C C)) := by
  have s := CSGap.sq_mono K O _ _ hc h
  exact CSGap.sq_mono K O _ _ (O.mul_nonneg _ _ hc hc) s

end MKMono

#print axioms MKMono.prod_mono
#print axioms MKMono.pow4_mono
