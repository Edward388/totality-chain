/-
  lib/MatSmall.lean — T46 shared library, cycle 114: 2×2 and 3×3 matrix identities (lib_ring).

    det3                     3×3 determinant (Sarrus)
    det2_mul, det3_mul       det(AB) = det A · det B
    cayley2                  A² − tr(A)·A + det(A)·I = 0
    adj3, adj3_mul           A · adj A = det A · I  (3×3, entrywise)
  (small transfer matrices (YM), multiplicativity of DetChain.det2.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Det

namespace LibMatSmall
open DetChain LibRing LibSum LibMat LibDet

variable {R : Type} (K : CRing R)

/-- Entries of a matrix product (expanded for n = 2, 3). -/
def mm2 (A B : Nat → Nat → R) (i j : Nat) : R := K.add (K.mul (A i 0) (B 0 j)) (K.mul (A i 1) (B 1 j))
def mm3 (A B : Nat → Nat → R) (i j : Nat) : R :=
  K.add (K.add (K.mul (A i 0) (B 0 j)) (K.mul (A i 1) (B 1 j))) (K.mul (A i 2) (B 2 j))

def det3 (A : Nat → Nat → R) : R :=
  K.add (K.add (K.mul (A 0 0) (det2 K (A 1 1) (A 1 2) (A 2 1) (A 2 2)))
    (K.neg (K.mul (A 0 1) (det2 K (A 1 0) (A 1 2) (A 2 0) (A 2 2)))))
    (K.mul (A 0 2) (det2 K (A 1 0) (A 1 1) (A 2 0) (A 2 1)))

theorem det2_mul (A B : Nat → Nat → R) :
    det2 K (mm2 K A B 0 0) (mm2 K A B 0 1) (mm2 K A B 1 0) (mm2 K A B 1 1)
      = K.mul (det2 K (A 0 0) (A 0 1) (A 1 0) (A 1 1)) (det2 K (B 0 0) (B 0 1) (B 1 0) (B 1 1)) := by
  unfold det2 mm2; lib_ring

theorem det3_mul (A B : Nat → Nat → R) :
    det3 K (mm3 K A B) = K.mul (det3 K A) (det3 K B) := by
  unfold det3 det2 mm3; lib_ring

/-- **Cayley–Hamilton (2×2)**: A² − tr(A) A + det(A) I = 0, four entries. -/
theorem cayley2 (A : Nat → Nat → R) :
    let t := K.add (A 0 0) (A 1 1)
    let d := det2 K (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    K.add (K.add (mm2 K A A 0 0) (K.neg (K.mul t (A 0 0)))) d = K.zero ∧
    K.add (mm2 K A A 0 1) (K.neg (K.mul t (A 0 1))) = K.zero ∧
    K.add (mm2 K A A 1 0) (K.neg (K.mul t (A 1 0))) = K.zero ∧
    K.add (K.add (mm2 K A A 1 1) (K.neg (K.mul t (A 1 1)))) d = K.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (unfold mm2 det2; lib_ring) | (unfold mm2; lib_ring)

/-- Adjugate (3×3): adj_kj = (−1)^{k+j} · (minor with row j and column k deleted). -/
def adj3 (A : Nat → Nat → R) : Nat → Nat → R
  | 0, 0 => (K.add (K.mul (A 1 1) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 1))))
  | 0, 1 => (K.neg (K.add (K.mul (A 0 1) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 1)))))
  | 0, 2 => (K.add (K.mul (A 0 1) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 1))))
  | 1, 0 => (K.neg (K.add (K.mul (A 1 0) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 0)))))
  | 1, 1 => (K.add (K.mul (A 0 0) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 0))))
  | 1, 2 => (K.neg (K.add (K.mul (A 0 0) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 0)))))
  | 2, 0 => (K.add (K.mul (A 1 0) (A 2 1)) (K.neg (K.mul (A 1 1) (A 2 0))))
  | 2, 1 => (K.neg (K.add (K.mul (A 0 0) (A 2 1)) (K.neg (K.mul (A 0 1) (A 2 0)))))
  | 2, 2 => (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))
  | _, _ => K.zero

theorem lt3 {i : Nat} (h : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inr rfl)
      | succ i => exact absurd h (by intro h'; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i))))))

/-- **A · adj A = det A · I** (3×3, entrywise). -/
theorem adj3_mul (A : Nat → Nat → R) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    mm3 K A (adj3 K A) i j = K.mul (det3 K A) (cond (Nat.beq i j) K.one K.zero) := by
  rcases lt3 hi with rfl | rfl | rfl <;> rcases lt3 hj with rfl | rfl | rfl
  · show K.add (K.add (K.mul (A 0 0) (K.add (K.mul (A 1 1) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 1))))) (K.mul (A 0 1) (K.neg (K.add (K.mul (A 1 0) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 0))))))) (K.mul (A 0 2) (K.add (K.mul (A 1 0) (A 2 1)) (K.neg (K.mul (A 1 1) (A 2 0))))) = K.mul (det3 K A) K.one
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 0 0) (K.neg (K.add (K.mul (A 0 1) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 1)))))) (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 0)))))) (K.mul (A 0 2) (K.neg (K.add (K.mul (A 0 0) (A 2 1)) (K.neg (K.mul (A 0 1) (A 2 0)))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 0 0) (K.add (K.mul (A 0 1) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 1))))) (K.mul (A 0 1) (K.neg (K.add (K.mul (A 0 0) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 0))))))) (K.mul (A 0 2) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 1 0) (K.add (K.mul (A 1 1) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 1))))) (K.mul (A 1 1) (K.neg (K.add (K.mul (A 1 0) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 0))))))) (K.mul (A 1 2) (K.add (K.mul (A 1 0) (A 2 1)) (K.neg (K.mul (A 1 1) (A 2 0))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 1 0) (K.neg (K.add (K.mul (A 0 1) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 1)))))) (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 0)))))) (K.mul (A 1 2) (K.neg (K.add (K.mul (A 0 0) (A 2 1)) (K.neg (K.mul (A 0 1) (A 2 0)))))) = K.mul (det3 K A) K.one
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 1 0) (K.add (K.mul (A 0 1) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 1))))) (K.mul (A 1 1) (K.neg (K.add (K.mul (A 0 0) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 0))))))) (K.mul (A 1 2) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 2 0) (K.add (K.mul (A 1 1) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 1))))) (K.mul (A 2 1) (K.neg (K.add (K.mul (A 1 0) (A 2 2)) (K.neg (K.mul (A 1 2) (A 2 0))))))) (K.mul (A 2 2) (K.add (K.mul (A 1 0) (A 2 1)) (K.neg (K.mul (A 1 1) (A 2 0))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 2 0) (K.neg (K.add (K.mul (A 0 1) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 1)))))) (K.mul (A 2 1) (K.add (K.mul (A 0 0) (A 2 2)) (K.neg (K.mul (A 0 2) (A 2 0)))))) (K.mul (A 2 2) (K.neg (K.add (K.mul (A 0 0) (A 2 1)) (K.neg (K.mul (A 0 1) (A 2 0)))))) = K.mul (det3 K A) K.zero
    unfold det3 det2; lib_ring
  · show K.add (K.add (K.mul (A 2 0) (K.add (K.mul (A 0 1) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 1))))) (K.mul (A 2 1) (K.neg (K.add (K.mul (A 0 0) (A 1 2)) (K.neg (K.mul (A 0 2) (A 1 0))))))) (K.mul (A 2 2) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) = K.mul (det3 K A) K.one
    unfold det3 det2; lib_ring

end LibMatSmall

#print axioms LibMatSmall.det3_mul
#print axioms LibMatSmall.cayley2
#print axioms LibMatSmall.adj3_mul

#print axioms LibMatSmall.det2_mul
#print axioms LibMatSmall.lt3
