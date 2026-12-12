/-
  lib/CharPolyC.lean — T46 shared library, cycle 615 (G366): standard form of the local factor.

  any commutative ring, M any n×n, c_k(M) := (−1)^k D_k(I, −M, 0):
    char_std    det(I − xM) = Σ_{k≤n} (−1)^k x^k c_k(M)
    c0          c_0 = 1
    c1          c_1 = tr M
    c2          c_2 = e₂(M)
    cn          c_n = det M
  Lean 4 core only, no axioms.
-/
import lib.CharCoef

namespace LibCharPolyC
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibCharLin LibCharCoef

variable {R : Type} (K : CRing R)

def c (k n : Nat) (M : Nat → Nat → R) : R := K.mul (sg K k) (D K k n (idM K) (neg K M) K.zero)

/-- **det(I − xM) = Σ_{k≤n} (−1)^k x^k c_k(M).** -/
theorem char_std (n : Nat) (M : Nat → Nat → R) (x : R) :
    det K n (LibEulerSum.imx K M x) = sum (toSemi K) (fun k => K.mul (K.mul (sg K k) (pw K x k)) (c K k n M)) (rng (n + 1)) := by
  rw [char_poly]
  apply sum_ext (toSemi K); intro k
  show _ = K.mul (K.mul (sg K k) (pw K x k)) (K.mul (sg K k) (D K k n (idM K) (neg K M) K.zero))
  have hs := LibCompanionChar.sg_sq K k
  generalize D K k n (idM K) (neg K M) K.zero = d; generalize pw K x k = p
  generalize sg K k = s at hs ⊢
  have e : K.mul (K.mul s p) (K.mul s d) = K.mul (K.mul s s) (K.mul p d) := by lib_ring
  rw [e, hs]; lib_ring

theorem c0 (n : Nat) (M : Nat → Nat → R) : c K 0 n M = K.one := by
  show K.mul K.one (D K 0 n (idM K) (neg K M) K.zero) = K.one
  rw [D_zero]
  have h : det K n (LibDetPert.pl K (idM K) (neg K M) K.zero) = det K n (idM K) := LibDetPert2.pl_zero K _ _ n
  rw [h, det_ident]; lib_ring

theorem c1 (n : Nat) (M : Nat → Nat → R) : c K 1 n M = trace (toSemi K) n M := by
  show K.mul (K.mul K.one (K.neg K.one)) (D K 1 n (idM K) (neg K M) K.zero) = _
  rw [D1_id, show trace (toSemi K) n (neg K M) = K.neg (trace (toSemi K) n M) from LibSum.sum_neg K _ _]
  generalize trace (toSemi K) n M = t; lib_ring

theorem c2 (n : Nat) (M : Nat → Nat → R) : c K 2 n M = LibCharQuad.e2 K n M := by
  show K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (D K 2 n (idM K) (neg K M) K.zero) = _
  rw [D2_e2]; generalize LibCharQuad.e2 K n M = e; lib_ring

theorem cn (n : Nat) (M : Nat → Nat → R) : c K n n M = det K n M := by
  show K.mul (sg K n) (D K n n (idM K) (neg K M) K.zero) = _
  rw [D_top, show det K n (neg K M) = K.mul (pw K (K.neg K.one) n) (det K n M) from LibDetScale.det_neg K n M]
  have hs := LibCompanionChar.sg_sq K n
  show K.mul (sg K n) (K.mul (sg K n) (det K n M)) = _
  generalize det K n M = d; generalize sg K n = s at hs ⊢
  have e : K.mul s (K.mul s d) = K.mul (K.mul s s) d := by lib_ring
  rw [e, hs]; lib_ring

end LibCharPolyC

#print axioms LibCharPolyC.char_std
#print axioms LibCharPolyC.c0
#print axioms LibCharPolyC.c1
#print axioms LibCharPolyC.c2
#print axioms LibCharPolyC.cn
