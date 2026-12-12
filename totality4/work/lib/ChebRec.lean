/-
  lib/ChebRec.lean — T46 shared library: the Chebyshev recurrence S_(n+2) = 2x S_(n+1) - S_n read on
  coefficients, over any commutative ring, as a reusable predicate:
    Rec S          [x^0] S_(n+2) = -[x^0] S_n,  [x^(j+1)] S_(n+2) = 2 [x^j] S_(n+1) - [x^(j+1)] S_n
    rec_T          the Chebyshev polynomials T_n of lib/ChebPoly satisfy it
    rec_unique     two solutions agreeing (coefficientwise) at n = 0, 1 agree for all n
    rec_add, rec_mulC, rec_x, rec_shift   closure under sums, scalars, multiplication by x, index shift
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPoly

namespace LibChebRec
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly

variable {R : Type} (K : CRing R)

/-- The Chebyshev recurrence, coefficientwise. -/
def Rec (S : Nat → List R) : Prop :=
  ∀ n, And (cf K (S (n + 2)) 0 = K.neg (cf K (S n) 0))
    (∀ j, cf K (S (n + 2)) (j + 1) = K.add (K.mul (two K) (cf K (S (n + 1)) j)) (K.neg (cf K (S n) (j + 1))))

theorem rec_T : Rec K (chT K) := fun n => ⟨cf_T2_zero K n, cf_T2_succ K n⟩

theorem rec_pair (A B : Nat → List R) (hA : Rec K A) (hB : Rec K B) (h0 : CEq K (A 0) (B 0)) (h1 : CEq K (A 1) (B 1)) :
    ∀ n, And (CEq K (A n) (B n)) (CEq K (A (n + 1)) (B (n + 1)))
  | 0 => ⟨h0, h1⟩
  | n + 1 => by
    have p := rec_pair A B hA hB h0 h1 n
    refine ⟨p.2, fun j => ?_⟩
    show cf K (A (n + 2)) j = cf K (B (n + 2)) j
    cases j with
    | zero => rw [(hA n).1, (hB n).1, p.1 0]
    | succ j => rw [(hA n).2 j, (hB n).2 j, p.2 j, p.1 (j + 1)]

/-- **Uniqueness.** -/
theorem rec_unique (A B : Nat → List R) (hA : Rec K A) (hB : Rec K B) (h0 : CEq K (A 0) (B 0)) (h1 : CEq K (A 1) (B 1))
    (n : Nat) : CEq K (A n) (B n) := (rec_pair K A B hA hB h0 h1 n).1

theorem rec_add (A B : Nat → List R) (hA : Rec K A) (hB : Rec K B) : Rec K (fun n => addP K (A n) (B n)) := fun n => by
  refine ⟨?_, fun j => ?_⟩
  · show cf K (addP K (A (n + 2)) (B (n + 2))) 0 = K.neg (cf K (addP K (A n) (B n)) 0)
    rw [cf_addP, cf_addP, (hA n).1, (hB n).1]; lib_ring
  · show cf K (addP K (A (n + 2)) (B (n + 2))) (j + 1)
      = K.add (K.mul (two K) (cf K (addP K (A (n + 1)) (B (n + 1))) j)) (K.neg (cf K (addP K (A n) (B n)) (j + 1)))
    rw [cf_addP, cf_addP, cf_addP, (hA n).2 j, (hB n).2 j]; lib_ring

theorem rec_mulC (c : R) (A : Nat → List R) (hA : Rec K A) : Rec K (fun n => mulC K c (A n)) := fun n => by
  refine ⟨?_, fun j => ?_⟩
  · show cf K (mulC K c (A (n + 2))) 0 = K.neg (cf K (mulC K c (A n)) 0)
    rw [cf_mulC, cf_mulC, (hA n).1]; lib_ring
  · show cf K (mulC K c (A (n + 2))) (j + 1)
      = K.add (K.mul (two K) (cf K (mulC K c (A (n + 1))) j)) (K.neg (cf K (mulC K c (A n)) (j + 1)))
    rw [cf_mulC, cf_mulC, cf_mulC, (hA n).2 j]; lib_ring

theorem rec_x (A : Nat → List R) (hA : Rec K A) : Rec K (fun n => K.zero :: A n) := fun n => by
  refine ⟨?_, fun j => ?_⟩
  · show K.zero = K.neg K.zero; lib_ring
  · show cf K (A (n + 2)) j = K.add (K.mul (two K) (cf K (K.zero :: A (n + 1)) j)) (K.neg (cf K (A n) j))
    cases j with
    | zero => rw [(hA n).1]; show _ = K.add (K.mul (two K) K.zero) _; lib_ring
    | succ j => rw [(hA n).2 j]; rfl

theorem rec_shift (A : Nat → List R) (hA : Rec K A) : Rec K (fun n => A (n + 1)) := fun n => hA (n + 1)

end LibChebRec

#print axioms LibChebRec.rec_T
#print axioms LibChebRec.rec_pair
#print axioms LibChebRec.rec_unique
#print axioms LibChebRec.rec_add
#print axioms LibChebRec.rec_mulC
#print axioms LibChebRec.rec_x
#print axioms LibChebRec.rec_shift
