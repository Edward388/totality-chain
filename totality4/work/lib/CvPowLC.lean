/-
  lib/CvPowLC.lean — T46 shared library (G1369): convolution powers of a positive log-concave sequence.

  Ordered commutative ring (YMChain.ORing):
    cpow A m        A^{⋆(m+1)}  (cpow A 0 = A, cpow A (m+1) = A ⋆ cpow A m)
    cpow_pos        A > 0 ⇒ every power > 0
    cpow_lc         A > 0 log-concave ⇒ every convolution power is log-concave
  (LibLCConv.conv_logconcave, LibLCGeom.cv_pos_ord.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv
import lib.LCGeom

namespace LibCvPowLC
open DetChain LibRing LibNewton YMChain LibLCConv

variable {R : Type} (K : CRing R) (O : ORing K)

def cpow (A : Nat → R) : Nat → Nat → R
  | 0 => A
  | m + 1 => cv K A (cpow A m)

theorem cpow_pos (A : Nat → R) (ha : ∀ k, Pos K O (A k)) : ∀ m k, Pos K O (cpow K A m k)
  | 0, k => ha k
  | m + 1, k => LibLCGeom.cv_pos_ord K O A (cpow K A m) ha (cpow_pos A ha m) k

/-- **Convolution powers of a positive log-concave sequence are log-concave.** -/
theorem cpow_lc (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) :
    ∀ m k, O.le (K.mul (cpow K A m k) (cpow K A m (k + 2))) (K.mul (cpow K A m (k + 1)) (cpow K A m (k + 1)))
  | 0, k => hla k
  | m + 1, k => conv_logconcave K O (cpow K A m) A (cpow_pos K O A ha m) (cpow_lc A ha hla m) ha hla k

end LibCvPowLC

#print axioms LibCvPowLC.cpow_pos
#print axioms LibCvPowLC.cpow_lc
