/-
  lib/TransferDet.lean — T46 shared library, cycle 442 (G110): determinant of a product of transfer matrices.

  any commutative ring:
    tm a g j        [[a_j, −g_j], [1, 0]]          (one step of the continuant, Continuant.transfer)
    tprod a g k     tm 0 · tm 1 · … · tm (k−1)   (tprod 0 = I)
    det_tm          det tm j = g_j
    det_tprod       det (tprod k) = Π_{j<k} g_j   (ContCassini.pr)
  (matrix version of the Cassini identity (ContCassini): determinant of the product = product of the determinants.)
  Lean 4 core only, no axioms.
-/
import lib.HeckeU
import lib.DetMulSmall

namespace LibTransferDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (a g : Nat → R)

def tm (j : Nat) : Nat → Nat → R := fun i l =>
  cond (Nat.beq i 0) (cond (Nat.beq l 0) (a j) (K.neg (g j))) (cond (Nat.beq l 0) K.one K.zero)

def tprod : Nat → Nat → Nat → R
  | 0 => idM K
  | k + 1 => mmul (toSemi K) 2 (tprod k) (tm K a g k)

theorem det_tm (j : Nat) : det K 2 (tm K a g j) = g j := by
  rw [det_two]
  show K.add (K.mul (a j) K.zero) (K.neg (K.mul (K.neg (g j)) K.one)) = g j
  lib_ring

/-- **det Π tm_j = Π g_j.** -/
theorem det_tprod : ∀ k, det K 2 (tprod K a g k) = LibContCassini.pr K g k
  | 0 => det_ident K 2
  | k + 1 => by
    show det K 2 (mmul (toSemi K) 2 (tprod K a g k) (tm K a g k)) = K.mul (LibContCassini.pr K g k) (g k)
    rw [LibDetMulSmall.det2_mul, det_tprod k, det_tm]

end LibTransferDet

#print axioms LibTransferDet.det_tm
#print axioms LibTransferDet.det_tprod
