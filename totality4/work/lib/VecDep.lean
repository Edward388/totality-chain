/-
  lib/VecDep.lean — T46 shared library, cycle 341 (G16): n + 1 vectors in Kⁿ are linearly dependent (field).

    det_col_zero     column k is 0 ⇒ det = 0
    dep_of_more      rows 0..n (n + 1 of them), columns 0..n−1 ⇒ ∃ x ≠ 0, Σ_{i≤n} x_i A_ij = 0 (j < n)
  (DetKernel2.ker applied to the (n+1)×(n+1) matrix with a zero column appended.)
  Lean 4 core only, no axioms.
-/
import lib.DetKernel2

namespace LibVecDep
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem det_col_zero (n : Nat) (A : Nat → Nat → R) (k : Nat) (hk : k < n) (h : ∀ r, A r k = K.zero) : det K n A = K.zero := by
  have := LibDetCol.det_col_smul K n A A k K.zero hk (fun r => by rw [h r]; lib_ring) (fun _ _ _ => rfl)
  rw [this]; lib_ring

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **n + 1 vectors (of length n) are linearly dependent.** -/
theorem dep_of_more (n : Nat) (A : Nat → Nat → R) :
    ∃ x : Nat → R, (∃ k, k < n + 1 ∧ x k ≠ K.zero) ∧
      ∀ j, j < n → sum (toSemi K) (fun i => K.mul (x i) (A i j)) (rng (n + 1)) = K.zero := by
  let A' : Nat → Nat → R := fun i j => cond (Nat.blt j n) (A i j) K.zero
  have hd : det K (n + 1) A' = K.zero := det_col_zero K (n + 1) A' n (Nat.lt_succ_self n) (fun r => by
    show cond (Nat.blt n n) _ _ = _; rw [LibDetAlt.blt_false (Nat.le_refl n)]; rfl)
  obtain ⟨x, hx0, hx⟩ := LibDetKernel2.ker K hK h10 inv hinv (n + 1) A' hd
  refine ⟨x, hx0, fun j hj => ?_⟩
  refine Eq.trans ?_ (hx j (Nat.lt_succ_of_lt hj))
  apply sum_ext (toSemi K); intro i
  show _ = K.mul (x i) (cond (Nat.blt j n) (A i j) K.zero)
  rw [LibDetAlt.blt_true hj]; rfl

end LibVecDep

#print axioms LibVecDep.det_col_zero
#print axioms LibVecDep.dep_of_more
