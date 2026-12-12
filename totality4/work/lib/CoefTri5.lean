/-
  lib/CoefTri5.lean — T46 shared library, cycle 659 (G468): block upper-triangular multiplicativity, scaling, small n for c₅.

    c_tri5   lower-left 0 block: c₅(M) = Σ_{a+b=5} c_a(A) c_b(C)
    c_sc5    c₅(λM) = λ⁵ c₅(M)
    e5_small n < 5 ⇒ e5 = 0
  Lean 4 core only, no axioms.
-/
import lib.TriE5Main
import lib.CoefMult
import lib.E5More

namespace LibCoefTri5
open DetChain LibRing LibSum LibSemi LibMat LibCharPolyC LibE3Rec LibE4Rec LibE5Rec LibTriE2 LibScaleTp

variable {R : Type} (K : CRing R) (n m : Nat) (M : Nat → Nat → R)

theorem c_tri5 (hz : ∀ i j, n ≤ i → j < n → M i j = K.zero) : c K 5 (n + m) M
    = K.add (K.add (K.add (K.add (K.add (c K 5 n M) (K.mul (c K 4 n M) (c K 1 m (shf n M)))) (K.mul (c K 3 n M) (c K 2 m (shf n M))))
        (K.mul (c K 2 n M) (c K 3 m (shf n M)))) (K.mul (c K 1 n M) (c K 4 m (shf n M)))) (c K 5 m (shf n M)) := by
  rw [c5_e5, c5_e5, c5_e5, c4_e4, c4_e4, c3_e3, c3_e3, c2, c2, c1, c1, LibTriE5Main.tri_e5 K m n M hz]

theorem c_sc5 (l : R) : c K 5 n (sc K l M) = K.mul (K.mul (K.mul (K.mul (K.mul l l) l) l) l) (c K 5 n M) := by
  rw [c5_e5, c5_e5, LibE5More.e5_sc]

theorem e5_small (h : n < 5) : e5 K n M = K.zero := (c5_e5 K n M).symm.trans (LibCoefMult.c_vanish K n M 5 h)

end LibCoefTri5

#print axioms LibCoefTri5.c_tri5
#print axioms LibCoefTri5.c_sc5
#print axioms LibCoefTri5.e5_small
