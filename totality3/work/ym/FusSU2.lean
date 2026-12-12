/-
  ym/FusSU2 — T45C-CL1-G-b step 5c: SU(2) is an instance of the abstract fusion data of ym/FusionCone, on the
  irreducibles j < L: level j, dimension d_j = j + 1, multiplicity N_{ijk} = cg(i, j, k) (ym/Fusion).
    sumR_cN     Σ_{i<L} (i + 1) f(i) in the ring is the cast of the natural weighted sum
    wsum_mono   the natural weighted sum grows with the truncation
    dim_le      Σ_{i<L} d_i N_{ijk} ≤ d_k d_j  (ym/CgSym.cg_dim_in at a larger truncation)
    lev_ok      N_{ijk} = 0 unless k ≤ i + j  (Fusion.cg_top)
    fusSU2      the instance
    lev2        the two-sided level rule  N_{ijk} = 0  or  (k ≤ i + j and j ≤ i + k), for ym/FusionCone2
  So ym/FusionCone.prod_cone and ym/FusionNorm.prod_norm apply to SU(2) with C(y) = Σ_{j<L} (j+1)² y^j.
  Lean 4 core only, no axioms.
-/
import ym.FusionNorm
import ym.CgSym
import ym.GaussMom
import ym.HeatUpper
import ym.B2Box
import ym.SU2CharExp

namespace FusSU2

open YMChain LinkIntegral ExpProdE SU2Char Fusion FusionCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumR_cN (f : Nat → Nat) : ∀ L,
    sumR K (fun i => K.mul (cN K (i + 1)) (cN K (f i))) L = cN K (CgDim.wsum f L)
  | 0 => rfl
  | L + 1 => by
    show K.add (sumR K (fun i => K.mul (cN K (i + 1)) (cN K (f i))) L) (K.mul (cN K (L + 1)) (cN K (f L))) =
      cN K (CgDim.wsum f L + (L + 1) * f L)
    rw [sumR_cN f L, cN_add K (CgDim.wsum f L), SU2CharExp.cN_mul K (L + 1)]

theorem wsum_mono (f : Nat → Nat) (L : Nat) : ∀ d, CgDim.wsum f L ≤ CgDim.wsum f (L + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show CgDim.wsum f L ≤ CgDim.wsum f (L + d) + (L + d + 1) * f (L + d)
    exact Nat.le_trans (wsum_mono f L d) (Nat.le_add_right _ _)

theorem dim_le (h1 : O.le K.zero K.one) (L j k : Nat) :
    O.le (sumR K (fun i => K.mul (cN K (i + 1)) (cN K (cg i j k))) L) (K.mul (cN K (k + 1)) (cN K (j + 1))) := by
  rw [sumR_cN K (fun i => cg i j k) L]
  have m := wsum_mono (fun i => cg i j k) L (k + j + 1)
  have hl : k + j < L + (k + j + 1) := by
    show k + j < L + (k + j) + 1
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  rw [CgSym.cg_dim_in j k _ hl] at m
  have c := GaussMom.cN_mono K O h1 _ _ m
  rw [SU2CharExp.cN_mul K, K.mul_comm] at c
  exact c

theorem lev_ok (i j k : Nat) : cN K (cg i j k) = K.zero ∨ k ≤ i + j := by
  cases Nat.lt_or_ge (i + j) k with
  | inl h => exact Or.inl (by rw [cg_top i j k h]; rfl)
  | inr h => exact Or.inr h

/-- **SU(2) as abstract fusion data** -/
def fusSU2 (h1 : O.le K.zero K.one) (L : Nat) : Fus K O L where
  lev := fun j => j
  d := fun j => cN K (j + 1)
  N := fun i j k => cN K (cg i j k)
  d_nn := fun i => B2Box.cN_nn K O h1 (i + 1)
  N_nn := fun i j k => B2Box.cN_nn K O h1 (cg i j k)
  dim := fun j k => dim_le K O h1 L j k
  lev_rule := fun i j k => lev_ok K i j k

/-- **the two-sided level rule** for ym/FusionCone2.prod_cone2 -/
theorem lev2 (i j k : Nat) : cN K (cg i j k) = K.zero ∨ (k ≤ i + j ∧ j ≤ i + k) := by
  cases Nat.lt_or_ge (i + j) k with
  | inl h => exact Or.inl (by rw [cg_top i j k h]; rfl)
  | inr h =>
    cases Nat.lt_or_ge (i + k) j with
    | inl h2 => exact Or.inl (by rw [L1Full.cg_comm i j k, HeatUpper.cg_low j i k h2]; rfl)
    | inr h2 => exact Or.inr ⟨h, h2⟩

end FusSU2

#print axioms FusSU2.sumR_cN
#print axioms FusSU2.wsum_mono
#print axioms FusSU2.dim_le
#print axioms FusSU2.lev_ok
#print axioms FusSU2.fusSU2
#print axioms FusSU2.lev2
