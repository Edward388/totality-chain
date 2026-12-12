/-
  lib/CGExplicit.lean — T46 shared library, cycle 556: explicit form of general Clebsch–Gordan.

  Any commutative ring, A any 2×2, t = tr A, d = det A:
    euler_dA     det(I − x·dA) = 1 − d t x + d³ x²
    cg_explicit  det(I − x(A⊗Sym²A)) = det(I − x Sym³A) · (1 − d t x + d³ x²)
    cg_poly      det(I − x(A⊗Sym²A)) = Σ_{k≤6} c_k x^k, c₁ = −t³ + td, c₂ = 2dt⁴ − 5t²d² + 3d³, c₃ = −d²t⁵ + d³t³ + 2td⁴,
                 c₄ = d³c₂, c₅ = d⁶c₁, c₆ = d⁹ (functional-equation form)   (G257)
  (CGGen2.cg_gen + GL2Inv.euler2; the Sym³ side is an expression in t, d via Sym3Euler.det_sym3_euler.)
  Lean 4 core only, no axioms.
-/
import lib.CGPow

namespace LibCGExplicit
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **det(I − x·dA) = 1 − d t x + d³x².** -/
theorem euler_dA (x : R) :
    det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x)
      = K.add (K.add K.one (K.neg (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1))) x)))
          (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
            (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul x x)) := by
  rw [LibGL2Inv.euler2, LibGL2Inv.tr2, LibDet.det_two]
  unfold det2; lib_ring

/-- **L(A⊗Sym²A) = L(Sym³A)·(1 − d t x + d³x²).** -/
theorem cg_explicit (x : R) :
    det K (2 * 3) (imx K (fl 3 (kron K A (s2 K A))) x)
      = K.mul (det K 4 (imx K (s3 K A) x))
          (K.add (K.add K.one (K.neg (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (A 0 0) (A 1 1))) x)))
            (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
              (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul x x))) := by
  rw [LibCGGen2.cg_gen, euler_dA]

/-- **Polynomial form in t, d of L(A⊗Sym²A)** (G257). -/
theorem cg_poly (x : R) : det K (2 * 3) (imx K (fl 3 (kron K A (s2 K A))) x) = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul K.one K.one) (K.mul (K.add (K.neg (K.mul K.one (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))))) (K.mul K.one (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) x)) (K.mul (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul x x))) (K.mul (K.add (K.add (K.neg (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul x x) x))) (K.mul (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.mul x x) x) x))) (K.mul (K.add (K.neg (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.mul (K.mul (K.mul (K.mul x x) x) x) x))) (K.mul (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x))) := by
  rw [cg_explicit]
  rw [show det K 4 (imx K (s3 K A) x) = det K 4 (LibSym3Euler.im4 K A x) from rfl, LibSym3Euler.det_sym3_euler]
  generalize (K.add (A 0 0) (A 1 1)) = t
  generalize (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) = d
  lib_ring

end LibCGExplicit

#print axioms LibCGExplicit.euler_dA
#print axioms LibCGExplicit.cg_explicit
#print axioms LibCGExplicit.cg_poly
