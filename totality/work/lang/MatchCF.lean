/-
  lang/MatchCF — the quadratic character (·/p) matches its ℓ-adic Galois representation, unconditionally (P1e'):
  every prime ℓ ≠ p has a prime of ℚ(ζ_p) above it, since Φ_p is squarefree mod ℓ (CycSqf) and has a monic
  irreducible factor mod ℓ (IrrEx).
    places_cyc       ∀ ℓ ≠ p, ∃ a place P of ℚ(ζ_p) with P.p = ℓ
    match_chiP_full  GalMatch (rhoChiP) (fun v i => tChiP p v.p i)
  Lean 4 core plus lang/MatchC, lang/CycSqf, lang/IrrEx; proofs by hand, no axioms.
-/
import lang.MatchC
import lang.CycSqf
import lang.IrrEx

namespace MatchCF

open NumField GalFin GalRep LGLGal CycAll CycChi

/-- every prime ℓ ≠ p has a prime of ℚ(ζ_p) above it. -/
theorem places_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ) (hne : v.p = j + 1 + 1 → False) :
    Exists fun P : Place (CycloIrr.nfCyc j hp) => P.p = v.p :=
  IrrEx.place_ex (CycloIrr.nfCyc j hp) v.p v.prime (CycSqf.sqf_cyc j hp v.p v.prime hne)

/-- **(·/p) matches ρ_(·/p) away from p**. -/
theorem match_chiP_full (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ : Nat) :
    GalMatch (rhoChiP j h hp hodd ℓ) (fun v i => MatchC.tChiP (j + 1 + 1) v.p i) :=
  MatchC.match_chiP j h hp hodd ℓ (places_cyc j hp)

end MatchCF

#print axioms MatchCF.places_cyc
#print axioms MatchCF.match_chiP_full
