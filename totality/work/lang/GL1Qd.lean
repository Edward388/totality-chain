/-
  lang/GL1Qd — the Galois side of the LGL statement for n = 1, F = ℚ and the quadratic character of ℚ(√d), d not a
  square (P1g): for every prime ℓ there is an irreducible ℓ-adic representation ρ : G_ℚ → GL_1(ℤ_ℓ) with
  det (X − ρ(Frob_p)) = X − (d/p) at every prime p > 2|d| + 2.
    gal_side_qd    ∃ ρ, Irreducible ρ ∧ GalMatch ρ (fun v i => tQd d v.p i)
  Lean 4 core plus lang/MatchQd, lang/GL1Chi; proofs by hand, no axioms.
-/
import lang.MatchQd
import lang.GL1Chi

namespace GL1Qd

open NumField GalFin GalRep LGLGal GalIrr

/-- **the Galois side of LGL for ℚ(√d)**: for every ℓ an irreducible ρ matching t_p = (1, (d/p)) for p ∉ S. -/
theorem gal_side_qd (d : Int) (hd : ∀ r : Int, r * r = d → False) (ℓ : Nat) :
    Exists fun ρ : GalRepL NFQ.nfQ ℓ 1 =>
      Irreducible ρ ∧ GalMatch ρ (fun v i => MatchQd.tQd d v.p i) :=
  ⟨RhoQd.rhoQd d hd ℓ, GL1Chi.irr_one _, MatchQd.match_qd d hd ℓ⟩

end GL1Qd

#print axioms GL1Qd.gal_side_qd
