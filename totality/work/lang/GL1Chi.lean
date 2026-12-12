/-
  lang/GL1Chi — the Galois side of the LGL statement for n = 1, F = ℚ and the quadratic character (·/p) (P1e'):
  for every prime ℓ there is an irreducible ℓ-adic representation ρ : G_ℚ → GL_1(ℤ_ℓ) with
  det (X − ρ(Frob_ℓ')) = X − (ℓ'/p) at every prime ℓ' ≠ p.
    irr_one          every GalRepL F ℓ 1 is irreducible (no 0 < r < 1)
    gal_side_chiP    ∃ ρ, Irreducible ρ ∧ GalMatch ρ (fun v i => tChiP p v.p i)
  Lean 4 core plus lang/MatchCF, lang/GalIrr; proofs by hand, no axioms.
-/
import lang.MatchCF
import lang.GalIrr

namespace GL1Chi

open NumField GalFin GalRep LGLGal GalIrr

/-- **every 1-dimensional ℓ-adic representation is irreducible**. -/
theorem irr_one {F : NF} {ℓ : Nat} (ρ : GalRepL F ℓ 1) : Irreducible ρ := fun h =>
  match h 0 with
  | ⟨_, h0, h1, _⟩ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h0 (Nat.le_of_lt_succ h1))

/-- **the Galois side of LGL for (·/p)**: for every ℓ an irreducible ρ matching t_ℓ' = (1, (ℓ'/p)) away from p. -/
theorem gal_side_chiP (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ : Nat) :
    Exists fun ρ : GalRepL NFQ.nfQ ℓ 1 =>
      Irreducible ρ ∧ GalMatch ρ (fun v i => MatchC.tChiP (j + 1 + 1) v.p i) :=
  ⟨CycChi.rhoChiP j h hp hodd ℓ, irr_one _, MatchCF.match_chiP_full j h hp hodd ℓ⟩

end GL1Chi

#print axioms GL1Chi.irr_one
#print axioms GL1Chi.gal_side_chiP
