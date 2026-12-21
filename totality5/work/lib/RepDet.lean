/-
  lib/RepDet.lean — T46 shared library, cycle 466 (G128a): determinant of an n-fold direct sum (block order of I_n ⊗ B).

  Any commutative ring, B (m×m):
    rep B m n        B ⊕ B ⊕ … ⊕ B  (n-fold, size m·n; rep 0 = empty matrix, rep (n+1) = B ⊕ rep n)
    det_rep          det (rep B m n) = (det B)^n
    tr_rep_pow       tr ((rep B m n)^k) = n·tr B^k
  (I_n ⊗ B flattened by index (i, j) ↦ i·m + j is exactly rep; Kronecker determinant det(I_n ⊗ B) = (det B)^n.)
  Lean 4 core only, no axioms.
-/
import lib.GL2Euler

namespace LibRepDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (B : Nat → Nat → R) (m : Nat)

def rep : Nat → Nat → Nat → R
  | 0 => fun _ _ => K.zero
  | n + 1 => dsum K B (rep n) m

def sz : Nat → Nat
  | 0 => 0
  | n + 1 => m + sz n

/-- **det (B ⊕ … ⊕ B) = (det B)^n.** -/
theorem det_rep : ∀ n, det K (sz m n) (rep K B m n) = pw K (det K m B) n
  | 0 => rfl
  | n + 1 => by
    show det K (m + sz m n) (dsum K B (rep K B m n) m) = K.mul (pw K (det K m B) n) (det K m B)
    rw [LibDsumDet.det_dsum, det_rep n]; exact K.mul_comm _ _

/-- **tr ((B ⊕ … ⊕ B)^k) = n · tr B^k.** -/
theorem tr_rep_pow (k : Nat) : ∀ n,
    trace (toSemi K) (sz m n) (mpow (toSemi K) (sz m n) (rep K B m n) k)
      = K.mul (castN K n) (trace (toSemi K) m (mpow (toSemi K) m B k))
  | 0 => by show K.zero = K.mul K.zero _; lib_ring
  | n + 1 => by
    show trace (toSemi K) (m + sz m n) (mpow (toSemi K) (m + sz m n) (dsum K B (rep K B m n) m) k) = _
    rw [LibDsumPow.tr_dsum_pow, tr_rep_pow k n]
    show _ = K.mul (K.add K.one (castN K n)) _; lib_ring

end LibRepDet

#print axioms LibRepDet.det_rep
#print axioms LibRepDet.tr_rep_pow
