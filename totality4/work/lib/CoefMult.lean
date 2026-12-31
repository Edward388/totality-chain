/-
  lib/CoefMult.lean — T46 shared library, cycle 634 (G415, G416, G419): multiplicativity results for local-factor coefficients c₁…c₄.

  Any commutative ring, c = CharPolyC.c (det(I − xM) = Σ (−x)^k c_k):
    c_dsum1…4   c_k(A⊕B) = Σ_{a+b=k} c_a(A) c_b(B)                (k ≤ 4)
    c_tri1…4    same formula when the lower-left block is 0 (A = upper left, C = shf n M)
    c_sc1…4     c_k(λM) = λ^k c_k(M)                               (character twist)
    c_vanish    n < k ⇒ c_k = 0;  e2/e3/e4_small
  Lean 4 core only, no axioms.
-/
import lib.TriE4

namespace LibCoefMult
open DetChain LibRing LibSum LibSemi LibMat LibEulerSum LibCharQuad LibCharPolyC LibE3Rec LibE4Rec LibTriE2 LibScaleTp

variable {R : Type} (K : CRing R) (n m : Nat) (A B : Nat → Nat → R)

theorem c_dsum1 : c K 1 (n + m) (dsum K A B n) = K.add (c K 1 n A) (c K 1 m B) := by
  rw [c1, c1, c1, LibDsumPow.tr_dsum]
theorem c_dsum2 : c K 2 (n + m) (dsum K A B n) = K.add (K.add (c K 2 n A) (K.mul (c K 1 n A) (c K 1 m B))) (c K 2 m B) := by
  rw [c2, c2, c2, c1, c1, LibE2Dsum.e2_dsum]
theorem c_dsum3 : c K 3 (n + m) (dsum K A B n)
    = K.add (K.add (K.add (c K 3 n A) (K.mul (c K 2 n A) (c K 1 m B))) (K.mul (c K 1 n A) (c K 2 m B))) (c K 3 m B) := by
  rw [c3_e3, c3_e3, c3_e3, c2, c2, c1, c1, LibE3Dsum.e3_dsum]
theorem c_dsum4 : c K 4 (n + m) (dsum K A B n)
    = K.add (K.add (K.add (K.add (c K 4 n A) (K.mul (c K 3 n A) (c K 1 m B))) (K.mul (c K 2 n A) (c K 2 m B))) (K.mul (c K 1 n A) (c K 3 m B))) (c K 4 m B) := by
  rw [c4_e4, c4_e4, c4_e4, c3_e3, c3_e3, c2, c2, c1, c1, LibE4Dsum.e4_dsum]

variable (M : Nat → Nat → R) (hz : ∀ i j, n ≤ i → j < n → M i j = K.zero)

theorem c_tri1 : c K 1 (n + m) M = K.add (c K 1 n M) (c K 1 m (shf n M)) := by
  rw [c1, c1, c1, tr_split]
include hz in
theorem c_tri2 : c K 2 (n + m) M = K.add (K.add (c K 2 n M) (K.mul (c K 1 n M) (c K 1 m (shf n M)))) (c K 2 m (shf n M)) := by
  rw [c2, c2, c2, c1, c1, tri_e2 K m n M hz]
include hz in
theorem c_tri3 : c K 3 (n + m) M
    = K.add (K.add (K.add (c K 3 n M) (K.mul (c K 2 n M) (c K 1 m (shf n M)))) (K.mul (c K 1 n M) (c K 2 m (shf n M)))) (c K 3 m (shf n M)) := by
  rw [c3_e3, c3_e3, c3_e3, c2, c2, c1, c1, LibTriE3.tri_e3 K m n M hz]
include hz in
theorem c_tri4 : c K 4 (n + m) M
    = K.add (K.add (K.add (K.add (c K 4 n M) (K.mul (c K 3 n M) (c K 1 m (shf n M)))) (K.mul (c K 2 n M) (c K 2 m (shf n M))))
        (K.mul (c K 1 n M) (c K 3 m (shf n M)))) (c K 4 m (shf n M)) := by
  rw [c4_e4, c4_e4, c4_e4, c3_e3, c3_e3, c2, c2, c1, c1, LibTriE4.tri_e4 K m n M hz]

variable (l : R)

theorem c_sc1 : c K 1 n (sc K l M) = K.mul l (c K 1 n M) := by rw [c1, c1, tr_sc]
theorem c_sc2 : c K 2 n (sc K l M) = K.mul (K.mul l l) (c K 2 n M) := by rw [c2, c2, e2_sc]
theorem c_sc3 : c K 3 n (sc K l M) = K.mul (K.mul (K.mul l l) l) (c K 3 n M) := by rw [c3_e3, c3_e3, e3_sc]
theorem c_sc4 : c K 4 n (sc K l M) = K.mul (K.mul (K.mul (K.mul l l) l) l) (c K 4 n M) := by rw [c4_e4, c4_e4, LibE4Scale.e4_sc]

theorem c_vanish (k : Nat) (h : n < k) : c K k n M = K.zero := by
  show K.mul (LibDet.sg K k) (LibDetPoly.D K k n (LibDet.idM K) (LibCharCoef.neg K M) K.zero) = K.zero
  rw [LibDetPoly.D_vanish K n k _ _ _ h]; generalize LibDet.sg K k = g; lib_ring

theorem e2_small (h : n < 2) : e2 K n M = K.zero := (c2 K n M).symm.trans (c_vanish K n M 2 h)
theorem e3_small (h : n < 3) : e3 K n M = K.zero := (c3_e3 K n M).symm.trans (c_vanish K n M 3 h)
theorem e4_small (h : n < 4) : e4 K n M = K.zero := (c4_e4 K n M).symm.trans (c_vanish K n M 4 h)

end LibCoefMult

#print axioms LibCoefMult.c_dsum4
#print axioms LibCoefMult.c_tri4
#print axioms LibCoefMult.c_sc4
#print axioms LibCoefMult.e4_small

#print axioms LibCoefMult.c_dsum1
#print axioms LibCoefMult.c_dsum2
#print axioms LibCoefMult.c_dsum3
#print axioms LibCoefMult.c_tri1
#print axioms LibCoefMult.c_tri2
#print axioms LibCoefMult.c_tri3
#print axioms LibCoefMult.c_sc1
#print axioms LibCoefMult.c_sc2
#print axioms LibCoefMult.c_sc3
#print axioms LibCoefMult.c_vanish
#print axioms LibCoefMult.e2_small
#print axioms LibCoefMult.e3_small
