/-
  lib/BlockEuler.lean — T46 shared library, cycle 509 (G175): multiplicativity of local factors for block upper-triangular matrices.

  Any commutative ring, M (n+m)×(n+m), M_{ij} = 0 (n ≤ i < n+m, j < n):
    block_euler   det(I − xM) = det(I − xA) · det(I − xB),  A = M (upper-left n×n), B_{ij} = M_{n+i, n+j}
  (DetBlock.det_block applied to I − xM; the lower-left block of I is also 0. Generalizes the direct-sum version EulerSum.det_dsum_euler —
   local factors are multiplicative in extensions of representations (subrepresentation, quotient).)
  Lean 4 core only, no axioms.
-/
import lib.TracePow34

namespace LibBlockEuler
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R)

/-- **det(I − xM) = det(I − xA) det(I − xB)** (block upper-triangular). -/
theorem block_euler (n m : Nat) (M : Nat → Nat → R) (x : R)
    (hM : ∀ i j, n ≤ i → i < n + m → j < n → M i j = K.zero) :
    det K (n + m) (imx K M x)
      = K.mul (det K n (imx K M x)) (det K m (imx K (fun i j => M (n + i) (n + j)) x)) := by
  rw [LibDetBlock.det_block K m n _ (fun i j hi hi' hj => by
    show K.add (indK (toSemi K) (decide (i = j))) (K.neg (K.mul x (M i j))) = K.zero
    rw [hM i j hi hi' hj,
      decide_eq_false (fun (e : i = j) => by subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj hi))]
    show K.add K.zero (K.neg (K.mul x K.zero)) = K.zero; lib_ring)]
  have e2 : det K m (fun i j => imx K M x (n + i) (n + j)) = det K m (imx K (fun i j => M (n + i) (n + j)) x) :=
    det_ext K m _ _ (fun i j _ _ => by
      show K.add (indK (toSemi K) (decide (n + i = n + j))) (K.neg (K.mul x (M (n + i) (n + j))))
        = K.add (indK (toSemi K) (decide (i = j))) (K.neg (K.mul x (M (n + i) (n + j))))
      rw [LibGS.decide_congr (p := n + i = n + j) (q := i = j) (add_cancel n i j) (fun h => by rw [h])])
  rw [e2]

end LibBlockEuler

#print axioms LibBlockEuler.block_euler
