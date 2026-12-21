/-
  lib/CGTri.lean — T46 shared library, cycle 536 (G213, G217): upper-triangular Clebsch–Gordan (no diagonalizability hypothesis).

  Any commutative ring, A 2×2, A₁₀ = 0 (Borel-form Satake matrix), a = A₀₀, d = A₁₁:
    kron_sym2_tri   L(T ⊗ Sym²A) = Π_aΠ_b (1 − T_aa (Sym²A)_bb x)  (T upper triangular n×n; KronTri + Sym2Tri)
    cg_tri          L(A ⊗ Sym²A) = L(Sym³A) · (1 − a·ad x)(1 − d·ad x)      (= L(Sym³A) L(A ⊗ det))
  (CGGen is the diagonalizable version; here upper triangular suffices — general over an algebraically closed field. Borel part of G142.)
  Lean 4 core only, no axioms.
-/
import lib.TriKronDet

namespace LibCGTri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (h10 : A 1 0 = K.zero)

include h10 in
/-- **L(T ⊗ Sym²A) = Π_aΠ_b(1 − T_aa s_bb x).** -/
theorem kron_sym2_tri (n : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) (x : R) :
    det K (n * 3) (imx K (fl 3 (kron K T (s2 K A))) x)
      = prodN K (fun a => prodN K (fun b => K.add K.one (K.neg (K.mul (K.mul (T a a) (s2 K A b b)) x))) 3) n :=
  LibKronTri.kron_tri_euler K n 2 T (s2 K A) x hT (LibSym2Tri.s2_tri K A h10)

include h10 in
/-- **L(A ⊗ Sym²A) = L(Sym³A) (1 − a·ad x)(1 − d·ad x)** (A upper triangular). -/
theorem cg_tri (x : R) :
    det K (2 * 3) (imx K (fl 3 (kron K A (s2 K A))) x) = K.mul (det K 4 (imx K (s3 K A) x)) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 1 1))) x))) (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 1 1))) x)))) := by
  rw [kron_sym2_tri K A h10 2 A (LibTriUnip.tri2 K A h10) x, LibSym3Tri.sym3_tri_euler K A h10 x]
  show K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0)))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1))) x))) K.one))) (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0)))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1))) x))) K.one))) K.one) = K.mul (K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) x))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) x)))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) x)))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) x)))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 1 1))) x))) (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 1 1))) x))))
  rw [h10]; lib_ring

end LibCGTri

#print axioms LibCGTri.kron_sym2_tri
#print axioms LibCGTri.cg_tri
