/-
  lib/DetScale.lean — T46 shared library, cycle 342 (G17): determinants of scalar multiples and inverse matrices.

    det_smul        det (cA) = cⁿ det A
    det_inv         A·B = I (i, k < n) ⇒ det A · det B = 1
    det_neg         det (−A) = (−1)ⁿ det A
  Lean 4 core only, no axioms.
-/
import lib.VecDep

namespace LibDetScale
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

/-- **det (cA) = cⁿ det A.** -/
theorem det_smul (c : R) : ∀ (n : Nat) (A : Nat → Nat → R), det K n (fun i j => K.mul c (A i j)) = K.mul (pw K c n) (det K n A)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1, A => by
    show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.mul c (A 0 j))) (det K n (minor (fun i j => K.mul c (A i j)) j))) (rng (n + 1))
      = K.mul (K.mul (pw K c n) c) (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
    refine Eq.trans ?_ (mul_sum (toSemi K) (K.mul (pw K c n) c) _ (rng (n + 1))).symm
    apply sum_ext (toSemi K); intro j
    have e := det_smul c n (minor A j)
    rw [show det K n (minor (fun i j => K.mul c (A i j)) j) = det K n (fun i k => K.mul c (minor A j i k)) from rfl, e]
    show _ = K.mul (K.mul (pw K c n) c) (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
    lib_ring

/-- **A·B = I ⇒ det A · det B = 1.** -/
theorem det_inv (n : Nat) (A B : Nat → Nat → R) (h : ∀ i k, i < n → k < n → mmul (toSemi K) n A B i k = idM K i k) :
    K.mul (det K n A) (det K n B) = K.one := by
  rw [← LibDetMul.det_mul, ← det_ident K n]
  exact det_ext K n _ _ h

theorem det_neg (n : Nat) (A : Nat → Nat → R) :
    det K n (fun i j => K.neg (A i j)) = K.mul (pw K (K.neg K.one) n) (det K n A) := by
  rw [← det_smul K (K.neg K.one) n A]
  exact det_ext K n _ _ (fun i j _ _ => by show K.neg (A i j) = K.mul (K.neg K.one) (A i j); lib_ring)

end LibDetScale

#print axioms LibDetScale.det_smul
#print axioms LibDetScale.det_inv
#print axioms LibDetScale.det_neg
