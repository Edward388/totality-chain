/-
  lang/LGLGeo — the LGL statement over ℚ with integer Hecke eigenvalues, both directions, with the geometric
  (de Rham, Hodge–Tate) condition (item P2e of the LGL model table), on lang/LGLAut and lang/LGLHT.
    LGLAutG    automorphic → Galois: LGLAut with λ exposed and, in the conclusion, Hodge–Tate weights λ_j + 1 − j
               at ℓ (HTMatch includes de Rham)
    LGLGalG    Galois → automorphic: an absolutely irreducible ρ, unramified at almost all p with integer Frobenius
               polynomials t, de Rham at ℓ with Hodge–Tate weights λ_j + 1 − j (λ dominant, so the weights are
               distinct: regular), comes from a K_∞-finite regular algebraic cusp form of weight λ with Hecke
               eigenvalues t
    LGLGeo     both
    TowerExists     every ℓ has an AlgClos tower. DeRhamW and HTMatch quantify over all towers, so without this
                    the geometric conditions are vacuous (LGL model table rows 13, 18): LGLGeo is published only
                    together with a proof of TowerExists (P2d-0), never with TowerExists as a hypothesis.
    lglAut_of_geo   LGLAutG → LGLAut (the geometric statement is stronger)
  Injectivity (π ↦ ρ well defined on isomorphism classes, and conversely) follows from strong multiplicity one and
  Brauer–Nesbitt with Chebotarev density, which are theorems, not part of the conjecture.
  Lean 4 core plus lang/LGLAut, lang/LGLHT; definitions and one theorem, no axioms.
-/
import lang.LGLAut
import lang.LGLHT

namespace LGLGeo

open NumField AdeleQ LevelK AutForm GalRep LGLGal CuspForm RegAlg HeckeGLn GalIrr GalRepW OrdPrime
  AlgClos LGLHT LGLAut

/-- **automorphic → Galois, geometric**. -/
def LGLAutG : Prop :=
  ∀ (F : NF) (n N : Nat) (φ : MatA → Cq) (tC : Nat → Nat → Cq) (t : Nat → Nat → Int) (lam : List Int),
    degZ F.f = 1 → 1 ≤ n → CuspForm F n N φ → KFiniteQ F n φ → NonZeroForm F n φ → RegAlgL F n φ lam →
    HeckeEigen F n N φ tC →
    (∀ p i, CqEq (tC p i) (intC (t p i))) → (∀ p, t p 0 = 1) →
    ∀ ℓ : Nat, PrimeN ℓ → Exists fun h : ZP => CoefIrr ℓ h ∧
      Exists fun ρ : GalRepW F ℓ n h => AbsIrrW ρ ∧ GalMatchO ρ (fun v i => t v.p i) ∧ HTMatch ρ lam

/-- **Galois → automorphic, geometric**. -/
def LGLGalG : Prop :=
  ∀ (F : NF) (n : Nat) (ℓ : Nat) (h : ZP) (ρ : GalRepW F ℓ n h) (t : Nat → Nat → Int) (lam : List Int),
    degZ F.f = 1 → 1 ≤ n → PrimeN ℓ → CoefIrr ℓ h → (∀ p, t p 0 = 1) →
    AbsIrrW ρ → GalMatchO ρ (fun v i => t v.p i) → lam.length = n → Dominant lam → HTMatch ρ lam →
    Exists fun N : Nat => Exists fun φ : MatA → Cq => Exists fun tC : Nat → Nat → Cq =>
      CuspForm F n N φ ∧ KFiniteQ F n φ ∧ NonZeroForm F n φ ∧ RegAlgL F n φ lam ∧ HeckeEigen F n N φ tC ∧
      ∀ p i, CqEq (tC p i) (intC (t p i))

/-- **LGL over ℚ with integer eigenvalues, both directions, geometric**. -/
def LGLGeo : Prop := LGLAutG ∧ LGLGalG

/-- every prime ℓ has an algebraic-closure tower (needed for the geometric conditions to mean anything). -/
def TowerExists : Prop := ∀ ℓ : Nat, PrimeN ℓ → Nonempty (Tower ℓ)

/-- the geometric forward statement implies LGLAut. -/
theorem lglAut_of_geo (H : LGLAutG) : LGLAut.LGLAut :=
  fun F n N φ tC t hF hn hc hk hz hr he ht h0 ℓ hl =>
    match hr with
    | ⟨h1, D, hD, lam, hlen, hdom, hact⟩ =>
      match H F n N φ tC t lam hF hn hc hk hz ⟨h1, D, hD, hlen, hdom, hact⟩ he ht h0 ℓ hl with
      | ⟨hW, hci, ρ, hirr, hm, _⟩ => ⟨hW, hci, ρ, hirr, hm⟩

end LGLGeo

#print axioms LGLGeo.LGLAutG
#print axioms LGLGeo.LGLGalG
#print axioms LGLGeo.LGLGeo
#print axioms LGLGeo.TowerExists
#print axioms LGLGeo.lglAut_of_geo
