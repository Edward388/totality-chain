/-
  lang/LGLAut — the automorphic-to-Galois half of the LGL statement over F = ℚ with rational-integral Hecke
  eigenvalues (a special case of Clozel's conjecture; open statement, no proof).
  Every K_∞-finite regular algebraic cusp form φ on GL_n(A_ℚ) of level N that is a Hecke eigenform with integer eigenvalues
  t (p, i) of T_(p,i) (unnormalized: (T_(p,i) φ)(g) = Σ_h φ(g h)) should have, for every prime ℓ,
  an absolutely irreducible ℓ-adic Galois representation ρ : G_ℚ → GL_n(W), W = ℤ_ℓ[y]/(h) with h irreducible
  over ℚ_ℓ (any finite extension, ramified or not; compatible system of finite levels; GalRepW) such that
  at almost all primes p the characteristic polynomial of Frobenius is Σ_i (−1)^i p^(i(i−1)/2) t (p, i) X^(n−i).
  Restrictions against the full conjecture: F = ℚ, eigenvalues in ℤ (not a general number field of coefficients).
  Primes of L_k are taken in orders with an integral basis that are good at p (OrdPrime, item P2c), so common
  index divisors cause no spurious ramification. Not yet in the conclusion (LGL model table, item P2d): the
  geometric (de Rham) property of ρ.
    intC z                 the integer z as a complex number
    NonZeroForm F n φ      φ(g) ≉ 0 for some g ∈ GL_n(A_F) (without it φ = 0 satisfies every hypothesis for every t,
                           and the statement would ask for a ρ with arbitrary Frobenius traces, which is false)
    LGLAut                 the statement
  Lean 4 core plus lang/HeckeGLn, lang/GalIrr, lang/OrdPrime; a definition, no axioms.
-/
import lang.HeckeGLn
import lang.GalIrr
import lang.OrdPrime

namespace LGLAut

open NumField AdeleQ LevelK AutForm GalRep LGLGal CuspForm RegAlg HeckeGLn GalIrr GalRepW OrdPrime

/-- the integer z as a complex number. -/
def intC (z : Int) : Cq := (rq (ratF z 0), LibCReal.realQ.zero)

/-- φ is not the zero form. -/
def NonZeroForm (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  Exists fun g : MatA => InGL F n g ∧ (CqEq (φ g) Cusp.cZero → False)

/-- LGLAut: every K_∞-finite regular algebraic cuspidal Hecke eigenform on GL_n over ℚ with integer Hecke
  eigenvalues has, for every prime ℓ, an absolutely irreducible ℓ-adic Galois representation (coefficients in a finite
  extension of ℚ_ℓ) whose Frobenius characteristic polynomials at almost all primes are the Hecke
  polynomials. -/
def LGLAut : Prop :=
  ∀ (F : NF) (n N : Nat) (φ : MatA → Cq) (tC : Nat → Nat → Cq) (t : Nat → Nat → Int),
    degZ F.f = 1 → 1 ≤ n → CuspForm F n N φ → KFiniteQ F n φ → NonZeroForm F n φ → RegAlg F n φ →
    HeckeEigen F n N φ tC →
    (∀ p i, CqEq (tC p i) (intC (t p i))) → (∀ p, t p 0 = 1) →
    ∀ ℓ : Nat, PrimeN ℓ → Exists fun h : ZP => CoefIrr ℓ h ∧
      Exists fun ρ : GalRepW F ℓ n h => AbsIrrW ρ ∧ GalMatchO ρ (fun v i => t v.p i)

end LGLAut

#print axioms LGLAut.intC
#print axioms LGLAut.NonZeroForm
#print axioms LGLAut.LGLAut
