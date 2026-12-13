/-
  lib/TlatUpTn.lean — T46 shared library, first part of U_p T_n = T_n U_p ((n, p) = 1): the two products of a
  determinant-n representative U_x = [[A, B], [0, D]] with U_b = [[1, b], [0, p]] are upper triangular with the same
  diagonal (A, p D):
    mat_xb      U_x U_b = [[A, A b + p B], [0, p D]]
    mat_bx      U_b U_x = [[A, B + b D], [0, p D]]
    tri_shift   [[A, β + t p D], [0, p D]] = e12(t) [[A, β], [0, p D]]
    tri_same    a Gamma_0(M)-invariant f takes the same value on [[A, β], [0, p D]] and [[A, β'], [0, p D]] when
                p D divides β − β'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldTn
import lib.TlatUp

namespace LibTlatUpTn
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibGamma0 LibHeckeLattice LibHeckeAct LibTlatOldTn

/-- The upper-triangular matrix [[A, β], [0, E]]. -/
def T3 (A : Nat) (β : Int) (E : Nat) : M2 Int := ⟨(A : Int), β, Z.zero, (E : Int)⟩

theorem mat_xb (A B D b P : Nat) :
    mmul Z (U A B D) (U 1 b P) = T3 A (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul (P : Int) (B : Int))) (P * D) := by
  rw [show U A B D = (⟨(A : Int), (B : Int), Z.zero, (D : Int)⟩ : M2 Int) from rfl,
    show U 1 b P = (⟨Z.one, (b : Int), Z.zero, (P : Int)⟩ : M2 Int) from rfl]
  unfold T3; rw [show ((P * D : Nat) : Int) = Z.mul (P : Int) (D : Int) from Int.natCast_mul P D]
  apply m2_ext <;> (dsimp only [mmul] <;> lib_ring)

theorem mat_bx (A B D b P : Nat) :
    mmul Z (U 1 b P) (U A B D) = T3 A (Z.add (B : Int) (Z.mul (b : Int) (D : Int))) (P * D) := by
  rw [show U A B D = (⟨(A : Int), (B : Int), Z.zero, (D : Int)⟩ : M2 Int) from rfl,
    show U 1 b P = (⟨Z.one, (b : Int), Z.zero, (P : Int)⟩ : M2 Int) from rfl]
  unfold T3; rw [show ((P * D : Nat) : Int) = Z.mul (P : Int) (D : Int) from Int.natCast_mul P D]
  apply m2_ext <;> (dsimp only [mmul] <;> lib_ring)

theorem tri_shift (A E : Nat) (β t : Int) :
    T3 A (Z.add β (Z.mul t (E : Int))) E = mmul Z (e12 Z t) (T3 A β E) := by
  unfold T3 e12
  apply m2_ext <;> (dsimp only [mmul] <;> lib_ring)

section
variable {V : Type} (K : CRing V)

/-- **Same value**: β ≡ β' mod E gives the same value of a Gamma_0(M)-invariant function. -/
theorem tri_same (M : Int) (f : V × V → V) (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω)
    (A E : Nat) (β β' : Int) (h : dv Z (E : Int) (Z.add β (Z.neg β'))) (ω : V × V) :
    f (actC K (T3 A β E) ω) = f (actC K (T3 A β' E) ω) := by
  obtain ⟨t, ht⟩ := h
  have e : β = Z.add β' (Z.mul t (E : Int)) := by
    rw [show β = Z.add (Z.add β (Z.neg β')) β' by lib_ring, ht]; lib_ring
  rw [e, tri_shift, actC_mul]
  exact hf _ (e12_G0 M t) _
end

end LibTlatUpTn

#print axioms LibTlatUpTn.mat_xb
#print axioms LibTlatUpTn.mat_bx
#print axioms LibTlatUpTn.tri_shift
#print axioms LibTlatUpTn.tri_same
