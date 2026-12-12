/-
  lib/Sym2Tri.lean — T46 shared library, cycle 521 (G190): symmetric-square local factor of an upper-triangular 2×2 (no diagonalization hypothesis).

  Any commutative ring, A 2×2, A₁₀ = 0:
    s2_tri         Sym²A is upper triangular (entries (1,0), (2,0), (2,1) are 0)
    sym2_tri_euler det(I − x Sym²A) = (1 − a²x)(1 − adx)(1 − d²x),  a = A₀₀, d = A₁₁
  (TriEuler.tri_euler: for a Borel-form Satake matrix the symmetric-square local factor is determined without semisimplicity.)
  Lean 4 core only, no axioms.
-/
import lib.TriMul

namespace LibSym2Tri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibSym2

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

include h10 in
theorem s2_tri : ∀ i j, j < i → i < 3 → s2 K A i j = K.zero := by
  intro i j hji hi
  rcases three i hi with rfl | rfl | rfl
  · exact absurd hji (Nat.not_lt_zero _)
  · rcases three j (Nat.lt_trans hji (by decide)) with rfl | rfl | rfl
    · show K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0)) = K.zero; rw [h10]; lib_ring
    · exact absurd hji (Nat.lt_irrefl _)
    · exact absurd hji (by decide)
  · rcases three j (Nat.lt_trans hji (by decide)) with rfl | rfl | rfl
    · show K.mul (A 1 0) (A 1 0) = K.zero; rw [h10]; lib_ring
    · show K.mul (A 1 0) (A 1 1) = K.zero; rw [h10]; lib_ring
    · exact absurd hji (Nat.lt_irrefl _)

include h10 in
/-- **det(I − x Sym²A) = (1 − a²x)(1 − adx)(1 − d²x)** (A upper triangular). -/
theorem sym2_tri_euler (x : R) :
    det K 3 (imx K (s2 K A) x)
      = K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (A 0 0)) x)))
          (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (A 1 1)) x))))
          (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (A 1 1)) x))) := by
  rw [LibTriEuler.tri_euler K (s2 K A) x 3 (s2_tri K A h10)]
  show K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (A 0 0)) x)))
      (K.mul (K.add K.one (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) x)))
        (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (A 1 1)) x))) K.one)) = _
  rw [h10]; lib_ring

end LibSym2Tri

#print axioms LibSym2Tri.s2_tri
#print axioms LibSym2Tri.sym2_tri_euler
