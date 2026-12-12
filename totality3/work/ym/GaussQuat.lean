/-
  ym/GaussQuat — T45, H0 step 7: unit quaternions act orthogonally on ℝ⁴, so the Gaussian moments are SU(2)-bi-invariant.

  For q = a + b i + c j + d k with a² + b² + c² + d² = 1, the matrices of x ↦ q x and x ↦ x q have orthonormal rows
  (qL_orth, qR_orth); with GaussRot.rot_inv, G(x^α ∘ L_q) = G(x^α ∘ R_q) = G(x^α) (bi_inv).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussRot

namespace GaussQuat

open SU2Char Gauss GaussPoly GaussSubst GaussRot

variable {R : Type} (K : DetChain.CRing R)

/-- left multiplication by q -/
def qL (a b c d : R) : Nat → Nat → R
  | 0, 0 => a | 0, 1 => K.neg b | 0, 2 => K.neg c | 0, 3 => K.neg d
  | 1, 0 => b | 1, 1 => a | 1, 2 => K.neg d | 1, 3 => c
  | 2, 0 => c | 2, 1 => d | 2, 2 => a | 2, 3 => K.neg b
  | 3, 0 => d | 3, 1 => K.neg c | 3, 2 => b | 3, 3 => a
  | _, _ => K.zero

/-- right multiplication by q -/
def qR (a b c d : R) : Nat → Nat → R
  | 0, 0 => a | 0, 1 => K.neg b | 0, 2 => K.neg c | 0, 3 => K.neg d
  | 1, 0 => b | 1, 1 => a | 1, 2 => d | 1, 3 => K.neg c
  | 2, 0 => c | 2, 1 => K.neg d | 2, 2 => a | 2, 3 => b
  | 3, 0 => d | 3, 1 => c | 3, 2 => K.neg b | 3, 3 => a
  | _, _ => K.zero

theorem lt4 : ∀ i : Nat, i < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  | n + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) h) (Nat.lt_irrefl 4)

theorem sum4 (f : Nat → R) : sumK K f 4 = K.add (K.add (K.add (K.add K.zero (f 0)) (f 1)) (f 2)) (f 3) := rfl

def nrm (a b c d : R) : R := K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c)) (K.mul d d)

theorem qL_orth (a b c d : R) (hn : nrm K a b c d = K.one) : Orth K 4 (qL K a b c d) := by
  intro i l hi hl
  rw [sum4, ← hn]
  unfold nrm
  rcases lt4 i hi with h | h | h | h <;> rcases lt4 l hl with g | g | g | g <;> subst h <;> subst g <;>
    first
      | (rw [if_pos rfl]; simp only [qL]; lib_ring)
      | (rw [if_neg (by decide)]; simp only [qL]; lib_ring)

theorem qR_orth (a b c d : R) (hn : nrm K a b c d = K.one) : Orth K 4 (qR K a b c d) := by
  intro i l hi hl
  rw [sum4, ← hn]
  unfold nrm
  rcases lt4 i hi with h | h | h | h <;> rcases lt4 l hl with g | g | g | g <;> subst h <;> subst g <;>
    first
      | (rw [if_pos rfl]; simp only [qR]; lib_ring)
      | (rw [if_neg (by decide)]; simp only [qR]; lib_ring)

/-- **SU(2)-bi-invariance of the Gaussian moments on ℝ⁴ = ℍ.** -/
theorem bi_inv (a b c d : R) (hn : nrm K a b c d = K.one) (α : List Nat) (hl : α.length = 4) :
    Gp K (substM K 4 (qL K a b c d) 0 α) = cN K (GM α) ∧ Gp K (substM K 4 (qR K a b c d) 0 α) = cN K (GM α) :=
  ⟨rot_inv K 4 _ (qL_orth K a b c d hn) α hl, rot_inv K 4 _ (qR_orth K a b c d hn) α hl⟩

end GaussQuat

#print axioms GaussQuat.qL_orth
#print axioms GaussQuat.bi_inv
