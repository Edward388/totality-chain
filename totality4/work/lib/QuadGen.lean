/-
  lib/QuadGen.lean — T46 shared library, cycle 126: general quadratic extension ring R[x]/(x² − s x − t).

  Pairs (u, v) ↦ u + v x, x² = s x + t (any commutative ring R):
    gR K s t : CRing (R × R)       (u₁ + v₁x)(u₂ + v₂x) = (u₁u₂ + t v₁v₂) + (u₁v₂ + v₁u₂ + s v₁v₂) x
    gconj                          conjugation x ↦ s − x: (u, v) ↦ (u + s v, −v)
    gnorm                          norm u² + s u v − t v²
    gnorm_mul                      N(αβ) = N(α) N(β)
    mul_gconj                      α · ᾱ = (N α, 0)
    gconj_mul                      conjugation preserves products
  Examples: ℤ[φ] (s = t = 1, φ² = φ + 1; character values of 2I), ℤ[ω] (s = t = −1), ℤ[i] (s = 0, t = −1). LibQuad.qR is the case s = 0.
  (2I character expansion of agent1 YM (values in ℤ[φ]), ℤ[ω]·ℤ[i] computations in LANGLANDS.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadExt
import lib.IntRing

namespace LibQuadGen
open DetChain LibRing LibQuad

variable {R : Type} (K : CRing R) (s t : R)

def gR : CRing (R × R) where
  add x y := (K.add x.1 y.1, K.add x.2 y.2)
  mul x y := (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2)), K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2)))
  neg x := (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc x y z := pext (by show K.add (K.add x.1 y.1) z.1 = K.add x.1 (K.add y.1 z.1); lib_ring)
    (by show K.add (K.add x.2 y.2) z.2 = K.add x.2 (K.add y.2 z.2); lib_ring)
  add_comm x y := pext (by show K.add x.1 y.1 = K.add y.1 x.1; lib_ring) (by show K.add x.2 y.2 = K.add y.2 x.2; lib_ring)
  zero_add x := pext (by show K.add K.zero x.1 = x.1; lib_ring) (by show K.add K.zero x.2 = x.2; lib_ring)
  add_neg x := pext (by show K.add x.1 (K.neg x.1) = K.zero; lib_ring) (by show K.add x.2 (K.neg x.2) = K.zero; lib_ring)
  mul_assoc x y z := pext
    (by
      show K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) z.1) (K.mul t (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))) z.2))
        = K.add (K.mul x.1 (K.add (K.mul y.1 z.1) (K.mul t (K.mul y.2 z.2)))) (K.mul t (K.mul x.2 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul s (K.mul y.2 z.2)))))
      lib_ring)
    (by
      show K.add (K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) z.2) (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))) z.1)) (K.mul s (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))) z.2))
        = K.add (K.add (K.mul x.1 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul s (K.mul y.2 z.2)))) (K.mul x.2 (K.add (K.mul y.1 z.1) (K.mul t (K.mul y.2 z.2))))) (K.mul s (K.mul x.2 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul s (K.mul y.2 z.2)))))
      lib_ring)
  mul_comm x y := pext (by show K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2)) = K.add (K.mul y.1 x.1) (K.mul t (K.mul y.2 x.2)); lib_ring)
    (by show K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2)) = K.add (K.add (K.mul y.1 x.2) (K.mul y.2 x.1)) (K.mul s (K.mul y.2 x.2)); lib_ring)
  one_mul x := pext (by show K.add (K.mul K.one x.1) (K.mul t (K.mul K.zero x.2)) = x.1; lib_ring)
    (by show K.add (K.add (K.mul K.one x.2) (K.mul K.zero x.1)) (K.mul s (K.mul K.zero x.2)) = x.2; lib_ring)
  distrib x y z := pext
    (by
      show K.add (K.mul x.1 (K.add y.1 z.1)) (K.mul t (K.mul x.2 (K.add y.2 z.2)))
        = K.add (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) (K.add (K.mul x.1 z.1) (K.mul t (K.mul x.2 z.2)))
      lib_ring)
    (by
      show K.add (K.add (K.mul x.1 (K.add y.2 z.2)) (K.mul x.2 (K.add y.1 z.1))) (K.mul s (K.mul x.2 (K.add y.2 z.2)))
        = K.add (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))) (K.add (K.add (K.mul x.1 z.2) (K.mul x.2 z.1)) (K.mul s (K.mul x.2 z.2)))
      lib_ring)

def gconj (x : R × R) : R × R := (K.add x.1 (K.mul s x.2), K.neg x.2)

def gnorm (x : R × R) : R := K.add (K.add (K.mul x.1 x.1) (K.mul s (K.mul x.1 x.2))) (K.neg (K.mul t (K.mul x.2 x.2)))

/-- **Multiplicativity of the norm.** -/
theorem gnorm_mul (x y : R × R) : gnorm K s t ((gR K s t).mul x y) = K.mul (gnorm K s t x) (gnorm K s t y) := by
  show K.add (K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2)))) (K.mul s (K.mul (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2)))))) (K.neg (K.mul t (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))) (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2)))))) = K.mul (K.add (K.add (K.mul x.1 x.1) (K.mul s (K.mul x.1 x.2))) (K.neg (K.mul t (K.mul x.2 x.2)))) (K.add (K.add (K.mul y.1 y.1) (K.mul s (K.mul y.1 y.2))) (K.neg (K.mul t (K.mul y.2 y.2))))
  lib_ring

/-- **α · ᾱ = (N α, 0).** -/
theorem mul_gconj (x : R × R) : (gR K s t).mul x (gconj K s x) = (gnorm K s t x, K.zero) := by
  apply pext
  · show K.add (K.mul x.1 (K.add x.1 (K.mul s x.2))) (K.mul t (K.mul x.2 (K.neg x.2))) = gnorm K s t x
    unfold gnorm; lib_ring
  · show K.add (K.add (K.mul x.1 (K.neg x.2)) (K.mul x.2 (K.add x.1 (K.mul s x.2)))) (K.mul s (K.mul x.2 (K.neg x.2))) = K.zero
    lib_ring

/-- **Conjugation preserves products.** -/
theorem gconj_mul (x y : R × R) : gconj K s ((gR K s t).mul x y) = (gR K s t).mul (gconj K s x) (gconj K s y) := by
  apply pext
  · show K.add (K.add (K.mul x.1 y.1) (K.mul t (K.mul x.2 y.2))) (K.mul s (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2))))
      = K.add (K.mul (K.add x.1 (K.mul s x.2)) (K.add y.1 (K.mul s y.2))) (K.mul t (K.mul (K.neg x.2) (K.neg y.2)))
    lib_ring
  · show K.neg (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul s (K.mul x.2 y.2)))
      = K.add (K.add (K.mul (K.add x.1 (K.mul s x.2)) (K.neg y.2)) (K.mul (K.neg x.2) (K.add y.1 (K.mul s y.2))))
          (K.mul s (K.mul (K.neg x.2) (K.neg y.2)))
    lib_ring

end LibQuadGen

/-- Test: in ℤ[φ], φ² = φ + 1, N(φ) = −1. -/
example : (LibQuadGen.gR LibInt.intR 1 1).mul (0, 1) (0, 1) = ((1 : Int), (1 : Int)) := by decide
example : LibQuadGen.gnorm LibInt.intR 1 1 ((0 : Int), (1 : Int)) = -1 := by decide

#print axioms LibQuadGen.gR
#print axioms LibQuadGen.gnorm_mul
#print axioms LibQuadGen.mul_gconj
#print axioms LibQuadGen.gconj_mul
