/-
  lib/DetPert.lean — T46 shared library, cycle 611 (G339a): first-order perturbation of the determinant.

  any commutative ring, A, B any n×n, x ∈ R:
    dq n A B x     explicit correction term (first-row expansion recursion)
    det_pert       det(A + xB) = det A + x · dq n A B x        (all n; Q given explicitly, without the axiom of choice)
  (first step of G339 (x² coefficient for general n): constant term = det A.)
  Lean 4 core only, no axioms.
-/
import lib.LinCoeffOps

namespace LibDetPert
open DetChain LibRing LibSum LibSemi LibMat LibDet

variable {R : Type} (K : CRing R)

def pl (A B : Nat → Nat → R) (x : R) : Nat → Nat → R := fun i j => K.add (A i j) (K.mul x (B i j))

def dq : Nat → (Nat → Nat → R) → (Nat → Nat → R) → R → R
  | 0, _, _, _ => K.zero
  | n + 1, A, B, x => sum (toSemi K) (fun j => K.mul (sg K j)
      (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq n (minor A j) (minor B j) x)))) (rng (n + 1))

/-- **det(A + xB) = det A + x · dq.** -/
theorem det_pert : ∀ (n : Nat) (A B : Nat → Nat → R) (x : R),
    det K n (pl K A B x) = K.add (det K n A) (K.mul x (dq K n A B x))
  | 0, _, _, x => by show K.one = K.add K.one (K.mul x K.zero); lib_ring
  | n + 1, A, B, x => by
    show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (pl K A B x 0 j)) (det K n (minor (pl K A B x) j))) (rng (n + 1))
      = K.add (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j))) (rng (n + 1)))
          (K.mul x (sum (toSemi K) (fun j => K.mul (sg K j)
            (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) x)))) (rng (n + 1))))
    have hm : ∀ j, det K n (minor (pl K A B x) j) = K.add (det K n (minor A j)) (K.mul x (dq K n (minor A j) (minor B j) x)) :=
      fun j => det_pert n (minor A j) (minor B j) x
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (K.mul (sg K j) (A 0 j)) (det K n (minor A j)))
      (K.mul x (K.mul (sg K j) (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) x)))))) (fun j => by
        show K.mul (K.mul (sg K j) (K.add (A 0 j) (K.mul x (B 0 j)))) (det K n (minor (pl K A B x) j)) = _
        have e := hm j
        generalize det K n (minor (pl K A B x) j) = D at e ⊢
        rw [e]
        generalize det K n (minor A j) = a; generalize dq K n (minor A j) (minor B j) x = q; generalize sg K j = s
        lib_ring) _) ?_
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
    exact congrArg (K.add _) (mul_sum (toSemi K) x _ _).symm

end LibDetPert

#print axioms LibDetPert.det_pert
