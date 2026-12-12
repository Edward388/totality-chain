/-
  lang/LGLGal — the Galois half of the LGL statement: "ρ matches the Hecke eigen-system t at almost all places".
  Built on lang/GalRep (ρ as a compatible family over finite Galois extensions L_k) and lang/SatakeT (the Hecke
  polynomial Σ (−1)^i q^(i(i−1)/2) t_i X^i).
    Unram ρ v          at every level there is a prime 𝔓 of L_k over v (a prime of L_k at a good prime of its
                       defining polynomial, so unramified in L_k), and each such 𝔓 has a Frobenius element in the
                       group list. This rules out the vacuous case of GalRep.HasFrobPoly (no prime above v).
    heckeChar n q t    X^n · heckePoly(1/X): the characteristic polynomial that ρ(Frob_v) must have
    GalMatch ρ t       there is a finite list S of primes such that every place v with v.p ∉ S is unramified
                       for ρ and ρ(Frob_v) has characteristic polynomial heckeChar n (N v) (t v) at every level
  Coefficients: ρ has values in GL_n(ℤ_ℓ) and the t_(v,i) are integers (Hecke field ℚ); a general coefficient field
  E is a later rung.
  Lean 4 core only; definitions, no axioms.
-/
import lang.SatakeT

namespace LGLGal

open NumField GalFin GalRep SatakeT

/-- **ρ is unramified at v** (in the sense used by the statement): every level has a prime over v, and every
  prime over v has a Frobenius element in the Galois group list. -/
def Unram {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) (v : Place F) : Prop :=
  (∀ k : Nat, Exists fun _ : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v => True) ∧
    ∀ k : Nat, ∀ Pa : PrimeAbove F (ρ.lev k).L (ρ.lev k).ι v,
      Exists fun a : Nat => Exists fun ha : a < (ρ.lev k).gal.G.length => Frob Pa ((ρ.lev k).gal.G.get ⟨a, ha⟩)

/-- the characteristic polynomial X^n · heckePoly(1/X). -/
def heckeChar (n q : Nat) (t : Nat → Int) : ZP := revList n (heckePoly n q t)

/-- **ρ matches the Hecke eigen-system t at almost all places.** t v i is the eigenvalue of T_(v,i). -/
def GalMatch {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) (t : Place F → Nat → Int) : Prop :=
  Exists fun S : List Nat => ∀ v : Place F, (v.p ∈ S → False) →
    Unram ρ v ∧ HasFrobPoly ρ v (heckeChar n (normP v) (t v))

end LGLGal

#print axioms LGLGal.Unram
#print axioms LGLGal.heckeChar
#print axioms LGLGal.GalMatch
