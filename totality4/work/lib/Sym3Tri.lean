/-
  lib/Sym3Tri.lean — T46 shared library, cycle 526 (G194): symmetric-cube local factor of an upper-triangular 2×2 (without a diagonalization hypothesis).

  Any commutative ring, A 2×2, A₁₀ = 0, a = A₀₀, d = A₁₁:
    four          i < 4 ⇒ i ∈ {0, 1, 2, 3}
    s3_tri        Sym³A is upper triangular (each lower entry has a factor A₁₀)
    sym3_tri_euler det(I − x Sym³A) = (1 − a³x)(1 − a²dx)(1 − ad²x)(1 − d³x)
  (TriEuler; entries extracted by script from the definition of Sym3.s3.)
  Lean 4 core only, no axioms.
-/
import lib.TriDet

namespace LibSym3Tri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibSym3

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

theorem four (i : Nat) (hi : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i => cases i with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ i => cases i with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ i => exact absurd hi (by
            show ¬ (i + 4 < 4)
            exact Nat.not_lt_of_le (Nat.le_add_left 4 i))

include h10 in
theorem s3_tri : ∀ i j, j < i → i < 4 → s3 K A i j = K.zero := by
  intro i j hji hi
  rcases four i hi with rfl | rfl | rfl | rfl <;> rcases four j (Nat.lt_trans hji hi) with rfl | rfl | rfl | rfl
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0))) (K.mul K.one K.one))) = K.zero; rw [h10]; lib_ring
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) (A 0 0)) (K.mul K.one K.one))) = K.zero; rw [h10]; lib_ring
  · show (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) (A 0 0)) (K.mul (A 1 1) K.one))) (K.mul K.one (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) K.one) (K.mul K.one (A 0 1))))) = K.zero; rw [h10]; lib_ring
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · show (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) (A 1 0)) K.one) (K.mul K.one K.one))) = K.zero; rw [h10]; lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) K.one) (K.mul (A 1 1) K.one))) = K.zero; rw [h10]; lib_ring
  · show (K.mul K.one (K.mul (K.mul (A 1 0) K.one) (K.mul (K.mul (A 1 1) (A 1 1)) K.one))) = K.zero; rw [h10]; lib_ring
  · exact absurd hji (by decide)

include h10 in
/-- **det(I − x Sym³A) = Π_j(1 − a^(3−j) d^j x)** (A upper triangular). -/
theorem sym3_tri_euler (x : R) : det K 4 (imx K (s3 K A) x) = K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) x))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) x)))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) x)))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) x))) := by
  rw [LibTriEuler.tri_euler K (s3 K A) x 4 (s3_tri K A h10)]
  show K.mul (K.add K.one (K.neg (K.mul (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0))) (K.mul K.one K.one))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (A 0 0) (A 0 0))) (K.mul (A 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) (A 0 0)) (K.mul K.one (A 0 1))))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.add (K.mul K.one (K.mul (K.mul K.one (A 0 0)) (K.mul (K.mul (A 1 1) (A 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) K.one) (K.mul (A 1 1) (A 0 1))))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) K.one))) x))) K.one))) = _
  rw [h10]; lib_ring

end LibSym3Tri

#print axioms LibSym3Tri.s3_tri
#print axioms LibSym3Tri.sym3_tri_euler

#print axioms LibSym3Tri.four
