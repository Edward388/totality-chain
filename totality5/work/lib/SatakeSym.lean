/-
  lib/SatakeSym.lean — T46 shared library, cycle 578 (G289, G290): Satake products and upper-triangular Sym²·Sym³ local factors, tr Sym⁵ = χ₅.

  Any commutative ring:
    sat2_sym2    A₁₀ = 0 ⇒ det(I − x Sym²A) = Π_{i≤2}(1 − satT a d 2 i · x)     (a = A₀₀, d = A₁₁)
    sat3_sym3    A₁₀ = 0 ⇒ det(I − x Sym³A) = Π_{i≤3}(1 − satT a d 3 i · x)
    tr_S5_chi    tr Sym⁵A (Sym32.S5) = χ₅ (any A)
  Lean 4 core only, no axioms.
-/
import lib.SU2SatakeTop

namespace LibSatakeSym
open DetChain LibRing LibSum LibSemi LibMat LibDet LibCircDet LibEulerSum LibSU2Satake LibSU2Char

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (x : R)

theorem sat2_sym2 (h10 : A 1 0 = K.zero) :
    det K 3 (imx K (LibSym2.s2 K A) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (satT K (A 0 0) (A 1 1) 2 i) x))) 3 := by
  rw [LibSym2Tri.sym2_tri_euler K A h10 x]
  show _ = (K.mul (K.add K.one (K.neg (K.mul (K.mul K.one (K.mul (K.mul K.one (A 1 1)) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (A 0 0)) (K.mul K.one (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one (A 0 0)) (A 0 0)) K.one) x))) K.one)))
  lib_ring

theorem sat3_sym3 (h10 : A 1 0 = K.zero) :
    det K 4 (imx K (LibSym3.s3 K A) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (satT K (A 0 0) (A 1 1) 3 i) x))) 4 := by
  rw [LibSym3Tri.sym3_tri_euler K A h10 x]
  show _ = (K.mul (K.add K.one (K.neg (K.mul (K.mul K.one (K.mul (K.mul (K.mul K.one (A 1 1)) (A 1 1)) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (A 0 0)) (K.mul (K.mul K.one (A 1 1)) (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one (A 0 0)) (A 0 0)) (K.mul K.one (A 1 1))) x))) (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one (A 0 0)) (A 0 0)) (A 0 0)) K.one) x))) K.one))))
  lib_ring

/-- **tr Sym⁵A = χ₅.** -/
theorem tr_S5_chi : trace (toSemi K) 6 (LibSym32.S5 K A) = chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 5 := by
  show (K.add ((K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 0 0)) (A 0 0)))) (K.add ((K.add (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 0 1)) (A 1 0))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 0 0)) (A 1 1))))) (K.add ((K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 1)) (A 0 1)) (A 1 0)) (A 1 0))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 1)) (A 1 0)) (A 1 1)))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 1 1)) (A 1 1))))) (K.add ((K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 1) (A 0 1)) (A 1 0)) (A 1 0)) (A 1 1))) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 1)) (A 1 0)) (A 1 1)) (A 1 1)))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) (A 1 1)) (A 1 1))))) (K.add ((K.add (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (A 0 1) (A 1 0)) (A 1 1)) (A 1 1)) (A 1 1))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) (A 1 1)) (A 1 1))))) (K.add ((K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) (A 1 1)) (A 1 1)))) K.zero)))))) = (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))))))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))))))))
  lib_ring

end LibSatakeSym

#print axioms LibSatakeSym.sat2_sym2
#print axioms LibSatakeSym.sat3_sym3
#print axioms LibSatakeSym.tr_S5_chi
