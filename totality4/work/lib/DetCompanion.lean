/-
  lib/DetCompanion.lean — T46 shared library: the companion matrix of a monic polynomial and its eigenvector
  (1, α, …, α^(m−1)) (agent1 LGL TowerExists: algebraic elements as eigenvalues, input to lib/DetTrick).
  For P(x) = x^m + Σ_(k<m) a_k x^k:
    comp m a j k = [k = j + 1] for j + 1 < m,   comp m a (m−1) k = −a_k
    comp_eig       P(α) = 0  ⇒  comp · (α^k)_k = α · (α^k)_k
    det_companion  P(α) = 0  ⇒  det(αI − comp) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetTrick

namespace LibDetCompanion
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetTrick

variable {R : Type} (K : CRing R)

def comp (m : Nat) (a : Nat → R) (j k : Nat) : R := cond (Nat.beq (j + 1) m) (K.neg (a k)) (idM K (j + 1) k)

/-- **The vector of powers is an eigenvector of the companion matrix.** -/
theorem comp_eig (m : Nat) (a : Nat → R) (α : R)
    (hP : pw K α m = K.neg (sum (toSemi K) (fun k => K.mul (a k) (pw K α k)) (rng m))) :
    ∀ j, j < m → mv K m (comp K m a) (pw K α) j = K.mul α (pw K α j) := by
  intro j hj
  show sum (toSemi K) (fun k => K.mul (cond (Nat.beq (j + 1) m) (K.neg (a k)) (idM K (j + 1) k)) (pw K α k)) (rng m) = _
  cases h : Nat.beq (j + 1) m with
  | true =>
    have e : j + 1 = m := Nat.eq_of_beq_eq_true h
    show sum (toSemi K) (fun k => K.mul (K.neg (a k)) (pw K α k)) (rng m) = _
    refine (sum_ext (toSemi K) _ (fun k => K.neg (K.mul (a k) (pw K α k))) (fun k => by lib_ring) _).trans ?_
    refine (sum_neg K (fun k => K.mul (a k) (pw K α k)) _).trans ?_
    rw [← hP, ← e]
    show K.mul (pw K α j) α = K.mul α (pw K α j)
    lib_ring
  | false =>
    have ne : j + 1 ≠ m := Nat.ne_of_beq_eq_false h
    have hlt : j + 1 < m := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hj) ne
    show sum (toSemi K) (fun k => K.mul (idM K (j + 1) k) (pw K α k)) (rng m) = _
    rw [sum_idM K m (pw K α) (j + 1) hlt]
    show K.mul (pw K α j) α = K.mul α (pw K α j)
    lib_ring

/-- **α is a root of det(xI − comp).** -/
theorem det_companion (n : Nat) (a : Nat → R) (α : R)
    (hP : pw K α (n + 1) = K.neg (sum (toSemi K) (fun k => K.mul (a k) (pw K α k)) (rng (n + 1)))) :
    det K (n + 1) (shiftM K α (comp K (n + 1) a)) = K.zero :=
  det_trick_one K n _ α (pw K α) (comp_eig K (n + 1) a α hP) rfl

end LibDetCompanion

#print axioms LibDetCompanion.comp_eig
#print axioms LibDetCompanion.det_companion
