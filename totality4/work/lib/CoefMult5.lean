/-
  lib/CoefMult5.lean — T46 shared library, cycle 653 (G454): multiplicativity of c₅ under direct sums (CharPolyC names).

    c_dsum5   c₅(A⊕B) = Σ_{a+b=5} c_a(A) c_b(B)
  Lean 4 core only, no axioms.
-/
import lib.E5DsumMain

namespace LibCoefMult5
open DetChain LibRing LibSum LibSemi LibMat LibEulerSum LibCharPolyC LibE3Rec LibE4Rec LibE5Rec

variable {R : Type} (K : CRing R) (n m : Nat) (A B : Nat → Nat → R)

theorem c_dsum5 : c K 5 (n + m) (dsum K A B n)
    = K.add (K.add (K.add (K.add (K.add (c K 5 n A) (K.mul (c K 4 n A) (c K 1 m B))) (K.mul (c K 3 n A) (c K 2 m B)))
        (K.mul (c K 2 n A) (c K 3 m B))) (K.mul (c K 1 n A) (c K 4 m B))) (c K 5 m B) := by
  rw [c5_e5, c5_e5, c5_e5, c4_e4, c4_e4, c3_e3, c3_e3, c2, c2, c1, c1, LibE5DsumMain.e5_dsum]

end LibCoefMult5

#print axioms LibCoefMult5.c_dsum5
