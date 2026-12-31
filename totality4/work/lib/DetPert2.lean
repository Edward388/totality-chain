/-
  lib/DetPert2.lean — T46 shared library, cycle 615 (G359a): second-order perturbation of the determinant.

  any commutative ring, A, B any n×n (DetPert.dq: det(A + xB) = det A + x·dq):
    dq2          explicit correction term
    dq_split     dq A B x = dq A B 0 + x · dq2 A B x
    det_pert2    det(A + xB) = det A + x·dq A B 0 + x²·dq2 A B x       (dq A B 0 = first derivative)
  Lean 4 core only, no axioms.
-/
import lib.SymQuad

namespace LibDetPert2
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDetPert

variable {R : Type} (K : CRing R)

def dq2 : Nat → (Nat → Nat → R) → (Nat → Nat → R) → R → R
  | 0, _, _, _ => K.zero
  | n + 1, A, B, x => sum (toSemi K) (fun j => K.mul (sg K j)
      (K.add (K.mul (B 0 j) (dq K n (minor A j) (minor B j) x)) (K.mul (A 0 j) (dq2 n (minor A j) (minor B j) x)))) (rng (n + 1))

theorem pl_zero (A B : Nat → Nat → R) (n : Nat) : det K n (pl K A B K.zero) = det K n A := by
  have h := det_pert K n A B K.zero
  rw [h]; generalize det K n A = a; generalize dq K n A B K.zero = q; lib_ring

theorem dq_split : ∀ (n : Nat) (A B : Nat → Nat → R) (x : R),
    dq K n A B x = K.add (dq K n A B K.zero) (K.mul x (dq2 K n A B x))
  | 0, _, _, x => by show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
  | n + 1, A, B, x => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B x) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) x)))) (rng (n + 1))
      = K.add (sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B K.zero) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) K.zero)))) (rng (n + 1)))
        (K.mul x (sum (toSemi K) (fun j => K.mul (sg K j)
          (K.add (K.mul (B 0 j) (dq K n (minor A j) (minor B j) x)) (K.mul (A 0 j) (dq2 K n (minor A j) (minor B j) x)))) (rng (n + 1))))
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (sg K j)
        (K.add (K.mul (B 0 j) (det K n (minor (pl K A B K.zero) j))) (K.mul (A 0 j) (dq K n (minor A j) (minor B j) K.zero))))
        (K.mul x (K.mul (sg K j) (K.add (K.mul (B 0 j) (dq K n (minor A j) (minor B j) x)) (K.mul (A 0 j) (dq2 K n (minor A j) (minor B j) x)))))) (fun j => by
      have e1 : det K n (minor (pl K A B x) j) = K.add (det K n (minor A j)) (K.mul x (dq K n (minor A j) (minor B j) x)) :=
        det_pert K n (minor A j) (minor B j) x
      have e0 : det K n (minor (pl K A B K.zero) j) = det K n (minor A j) := pl_zero K (minor A j) (minor B j) n
      rw [e1, e0, dq_split n (minor A j) (minor B j) x]
      generalize det K n (minor A j) = a; generalize dq K n (minor A j) (minor B j) K.zero = q0
      generalize dq2 K n (minor A j) (minor B j) x = q2; generalize dq K n (minor A j) (minor B j) x = q
      generalize sg K j = s; generalize B 0 j = b; generalize A 0 j = c
      lib_ring) _) ?_
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
    exact congrArg (K.add _) (mul_sum (toSemi K) x _ _).symm

/-- **det(A + xB) = det A + x·dq(A, B, 0) + x²·dq2(A, B, x).** -/
theorem det_pert2 (n : Nat) (A B : Nat → Nat → R) (x : R) :
    det K n (pl K A B x) = K.add (K.add (det K n A) (K.mul x (dq K n A B K.zero))) (K.mul (K.mul x x) (dq2 K n A B x)) := by
  rw [det_pert, dq_split]
  generalize det K n A = a; generalize dq K n A B K.zero = q; generalize dq2 K n A B x = r
  lib_ring

end LibDetPert2

#print axioms LibDetPert2.dq_split
#print axioms LibDetPert2.det_pert2

#print axioms LibDetPert2.pl_zero
