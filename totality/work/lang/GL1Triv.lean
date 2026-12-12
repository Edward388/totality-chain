/-
  lang/GL1Triv — the trivial character in the form of the LGL statement (P1h): ρ = (1) through Gal(ℚ(i)/ℚ), matching
  t_p = (1, 1) at every prime p ≠ 2. With GL1Qd (every quadratic character) this covers the integer-valued
  (Hecke field ℚ) characters of G_ℚ of finite order: a character with values ±1 is trivial or quadratic.
    rhoT, dimsT, invT    ρ(σ) = (1)
    levT, rhoTriv        the level representations (the fields, groups and transition maps of RhoI.rhoChi4)
    tTriv                t_p = (1, 1, 0, …)
    match_triv           GalMatch (rhoTriv ℓ) tTriv, S = {2} (unramifiedness from MatchI.match_v)
    gal_side_triv        ∃ ρ, Irreducible ρ ∧ GalMatch ρ tTriv
  Lean 4 core plus lang/GL1Chi; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.GL1Chi

namespace GL1Triv

open NumField ZPDeg3 GalFin GalRep SatakeT LGLGal NFQ AutI2 RhoI GalIrr

/-- ρ(σ) = (1). -/
def rhoT : Nat → Mat := fun _ => [[1]]

theorem dimsT (i : Nat) : SqDims 1 (rhoT i) := ⟨rfl, fun _ h => mem1 h⟩

theorem invT (m : Int) (i : Nat) : Exists fun B : Mat => SqDims 1 B ∧
    MatEqMod m (mmI 1 (rhoT i) B) (GalRep.idI 1) ∧ MatEqMod m (mmI 1 B (rhoT i)) (GalRep.idI 1) :=
  ⟨rhoT i, dimsT i, mat_refl _ _, mat_refl _ _⟩

/-- the level representation Gal(ℚ(i)/ℚ) → GL_1(ℤ/ℓ^k), σ ↦ 1. -/
def levT (ℓ k : Nat) : LevelRep nfQ ℓ 1 k where
  L := nfI
  ι := embQI
  gal := galI
  rho := rhoT
  dims := dimsT
  inv := fun i _ => invT _ i
  hom := fun _ _ _ _ _ _ _ => mat_refl _ _

/-- **the trivial character as an ℓ-adic Galois representation of ℚ**. -/
def rhoTriv (ℓ : Nat) : GalRepL nfQ ℓ 1 where
  lev := fun k => levT ℓ (k + 1)
  j := fun _ => embII
  over := fun _ => AutI.zero_of_ev _ rfl
  compat := fun _ _ _ _ _ _ => mat_refl _ _

/-- t_p = (1, 1, 0, …). -/
def tTriv : Nat → Int
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- **the trivial character matches ρ = (1) away from 2**. -/
theorem match_triv (ℓ : Nat) : GalMatch (rhoTriv ℓ) (fun _ i => tTriv i) :=
  ⟨[2], fun v hne => ⟨(MatchI.match_v ℓ v hne).1,
    fun _ _ _ _ _ => MatchC.frob_poly _ _ (fun i => tTriv i) 1 rfl rfl⟩⟩

/-- **the Galois side of LGL for the trivial character**. -/
theorem gal_side_triv (ℓ : Nat) :
    Exists fun ρ : GalRepL nfQ ℓ 1 => Irreducible ρ ∧ GalMatch ρ (fun _ i => tTriv i) :=
  ⟨rhoTriv ℓ, GL1Chi.irr_one _, match_triv ℓ⟩

end GL1Triv

#print axioms GL1Triv.rhoT
#print axioms GL1Triv.dimsT
#print axioms GL1Triv.invT
#print axioms GL1Triv.levT
#print axioms GL1Triv.rhoTriv
#print axioms GL1Triv.tTriv
#print axioms GL1Triv.match_triv
#print axioms GL1Triv.gal_side_triv
