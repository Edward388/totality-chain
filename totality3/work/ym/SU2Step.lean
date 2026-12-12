/-
  ym/SU2Step — T45C-CL1-G-b step 4a: one bond-moving product for SU(2), exponent kept.  Weights in the scaled cone
  0 ≤ b_i ≤ A y^{2i}, 0 ≤ b'_i ≤ A' y^{2i} with 0 ≤ y ≤ 1 and 8y⁴ ≤ 1 give, for every truncation L,
      Σ_{i,j<L} b_i b'_j d_i d_j cg(i, j, k) ≤ A A' (k + 1) y^{2k} (k + 1)² (k + 2),
  the SU(2) case of ym/FusionCone2.prod_cone2 (instance ym/FusSU2) with the level sum of ym/SU2Sum.
    step_su2    the statement above
  Lean 4 core only, no axioms.
-/
import ym.FusionCone2
import ym.FusSU2
import ym.SU2Sum

namespace SU2Step

open YMChain LinkIntegral ExpProdE SU2Char Fusion

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one SU(2) bond-moving product keeps the cone exponent** -/
theorem step_su2 (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one)
    (hx : O.le (K.add (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul (K.mul y y) (K.mul y y)))
      (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul (K.mul y y) (K.mul y y)))) K.one)
    (A A' : R) (hA : O.le K.zero A) (hA' : O.le K.zero A') (b b' : Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (K.mul A (pwR K y (i + i))))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (K.mul A' (pwR K y (i + i)))) (L k : Nat) :
    O.le (sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j))
        (K.mul (K.mul (cN K (i + 1)) (cN K (j + 1))) (cN K (cg i j k)))) L) L)
      (K.mul (K.mul A A') (K.mul (K.mul (cN K (k + 1)) (pwR K y (k + k)))
        (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.add (cN K (k + 1)) K.one)))) := by
  have p := FusionCone2.prod_cone2 K O (FusSU2.fusSU2 K O h1 L) h1 y hy0 hy1 A A' hA hA' b b' hb0 hb hb0' hb'
    (fun i j k => FusSU2.lev2 K i j k) k
  refine O.le_trans _ _ _ p ?_
  have AA := O.mul_nonneg _ _ hA hA'
  have dk : O.le K.zero (K.mul (cN K (k + 1)) (pwR K y (k + k))) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (AreaLower.pw_nn K O y hy0 h1 _)
  exact ExpProdTail.mul_le_l K O _ AA (ExpProdTail.mul_le_l K O _ dk (SU2Sum.sum_sq K O h1 y hy0 hx k L))

end SU2Step

#print axioms SU2Step.step_su2
