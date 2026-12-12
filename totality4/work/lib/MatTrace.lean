/-
  lib/MatTrace.lean — T46 shared library: the trace of square and rectangular matrices (any commutative ring).
    tr n A                  Σ_{i<n} A_ii
    tr_add, tr_smul         the trace is linear
    tr_comm                 A m × n, B n × m: tr_m(AB) = tr_n(BA)
    tr_ident                tr_n(I) = Σ_{i<n} 1
    tr_conj                 QP = I or PQ = I (n × n): tr(Q A P) = tr A   (similar matrices have equal trace)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HomMod

namespace LibMatTrace
open DetChain LibSemi LibSum LibLegSum LibMat LibHomMod

variable {R : Type} (K : CRing R)

/-- tr_n A = Σ_{i<n} A_ii. -/
def tr (n : Nat) (A : Nat → Nat → R) : R := sum (toSemi K) (fun i => A i i) (rng n)

theorem tr_add (n : Nat) (A B : Nat → Nat → R) : tr K n (madd' K A B) = K.add (tr K n A) (tr K n B) :=
  sum_add (toSemi K) (fun i => A i i) (fun i => B i i) (rng n)

theorem tr_smul (n : Nat) (c : R) (A : Nat → Nat → R) : tr K n (msmul K c A) = K.mul c (tr K n A) :=
  (mul_sum (toSemi K) c (fun i => A i i) (rng n)).symm

/-- **tr(AB) = tr(BA)** for A of size m × n and B of size n × m. -/
theorem tr_comm (m n : Nat) (A B : Nat → Nat → R) : tr K m (mcomp K n A B) = tr K n (mcomp K m B A) := by
  show sum (toSemi K) (fun i => sum (toSemi K) (fun k => K.mul (A i k) (B k i)) (rng n)) (rng m)
    = sum (toSemi K) (fun k => sum (toSemi K) (fun i => K.mul (B k i) (A i k)) (rng m)) (rng n)
  refine (sum_swap (toSemi K) (fun i k => K.mul (A i k) (B k i)) (rng n) (rng m)).trans ?_
  apply sum_ext (toSemi K); intro k
  apply sum_ext (toSemi K); intro i
  exact K.mul_comm _ _

theorem tr_ident (n : Nat) : tr K n (ident (toSemi K)) = sum (toSemi K) (fun _ => K.one) (rng n) :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun i _ => by
    show indK (toSemi K) (decide (i = i)) = K.one
    rw [decide_eq_true (rfl : i = i)]; rfl)

/-- tr(A M) = tr A when M agrees with the identity on [0, n)². -/
theorem tr_mul_id (n : Nat) (A M : Nat → Nat → R) (hM : ∀ i l, i < n → l < n → M i l = ident (toSemi K) i l) :
    tr K n (mcomp K n A M) = tr K n A :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun i hi => by
    have hi' := LibBinom.mem_rng hi
    show sum (toSemi K) (fun k => K.mul (A i k) (M k i)) (rng n) = A i i
    rw [sum_ext_mem (toSemi K) _ (fun k => K.mul (A i k) (ident (toSemi K) k i)) (rng n) (fun k hk => by
      rw [hM k i (LibBinom.mem_rng hk) hi'])]
    exact mmul_ident_r (toSemi K) n A i hi')

/-- **Similar matrices have the same trace**: PQ = I ⇒ tr(Q A P) = tr A. -/
theorem tr_conj (n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i l, i < n → l < n → mcomp K n P Q i l = ident (toSemi K) i l) :
    tr K n (mcomp K n (mcomp K n Q A) P) = tr K n A := by
  have e1 : tr K n (mcomp K n (mcomp K n Q A) P) = tr K n (mcomp K n Q (mcomp K n A P)) :=
    sum_ext (toSemi K) _ _ (fun i => mcomp_assoc K n n Q A P i i) (rng n)
  have e2 : tr K n (mcomp K n Q (mcomp K n A P)) = tr K n (mcomp K n (mcomp K n A P) Q) := tr_comm K n n _ _
  have e3 : tr K n (mcomp K n (mcomp K n A P) Q) = tr K n (mcomp K n A (mcomp K n P Q)) :=
    sum_ext (toSemi K) _ _ (fun i => mcomp_assoc K n n A P Q i i) (rng n)
  exact e1.trans (e2.trans (e3.trans (tr_mul_id K n A _ hPQ)))

end LibMatTrace

#print axioms LibMatTrace.tr_add
#print axioms LibMatTrace.tr_smul
#print axioms LibMatTrace.tr_comm
#print axioms LibMatTrace.tr_ident
#print axioms LibMatTrace.tr_mul_id
#print axioms LibMatTrace.tr_conj
