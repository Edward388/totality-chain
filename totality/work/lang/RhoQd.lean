/-
  lang/RhoQd — the quadratic character of Gal(ℚ(√d)/ℚ) as an ℓ-adic Galois representation (P1g6a): at every level
  L_k = ℚ(√d), ρ(id) = (1), ρ(conj) = (−1), transition maps the identity embedding ℚ(√d) → ℚ(√d).
  Compositions and restrictions among {id, conj} reduce to polynomials of degree ≤ 1 modulo y² − d, so the false
  cases give a nonzero y-coefficient ±2 by computation.
    embDD                the identity embedding ℚ(√d) → ℚ(√d)
    levD, homD, compatD  the level representation; compositions; restrictions
    rhoQd                the GalRepL ℚ ℓ 1
  Lean 4 core plus lang/QdAut, lang/RhoI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.QdAut
import lang.RhoI

namespace RhoQd

open NumField GalFin GalRep QdNF QdAut RhoI

section
variable (d : Int) (hd : ∀ r : Int, r * r = d → False)

/-- the identity embedding ℚ(√d) → ℚ(√d). -/
def embDD : Emb (nfD d hd) (nfD d hd) := ⟨[0, 1], 1, Nat.le_refl 1, (idD d hd).root⟩

theorem homD (m : Int) : ∀ a b c : Nat, ∀ ha : a < (galD d hd).G.length, ∀ hb : b < (galD d hd).G.length,
    ∀ hc : c < (galD d hd).G.length,
    IsComp ((galD d hd).G.get ⟨a, ha⟩) ((galD d hd).G.get ⟨b, hb⟩) ((galD d hd).G.get ⟨c, hc⟩) →
      MatEqMod m (rhoI c) (mmI 1 (rhoI a) (rhoI b))
  | 0, 0, 0, _, _, _, _ => mat_refl _ _
  | 0, 0, 1, _, _, _, h => Int.noConfusion (h 1 : (-2 : Int) = 0)
  | 0, 1, 0, _, _, _, h => Int.noConfusion (h 1 : (2 : Int) = 0) (fun e => Nat.noConfusion e)
  | 0, 1, 1, _, _, _, _ => mat_refl _ _
  | 1, 0, 0, _, _, _, h => Int.noConfusion (h 1 : (2 : Int) = 0) (fun e => Nat.noConfusion e)
  | 1, 0, 1, _, _, _, _ => mat_refl _ _
  | 1, 1, 0, _, _, _, _ => mat_refl _ _
  | 1, 1, 1, _, _, _, h => Int.noConfusion (h 1 : (-2 : Int) = 0)
  | a + 2, _, _, ha, _, _, _ => absurd ha (lt2 a)
  | 0, b + 2, _, _, hb, _, _ => absurd hb (lt2 b)
  | 1, b + 2, _, _, hb, _, _ => absurd hb (lt2 b)
  | 0, 0, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 0, 1, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 1, 0, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 1, 1, c + 2, _, _, hc, _ => absurd hc (lt2 c)

/-- **the level representation** Gal(ℚ(√d)/ℚ) → GL_1(ℤ/ℓ^k). -/
def levD (ℓ k : Nat) : LevelRep NFQ.nfQ ℓ 1 k where
  L := nfD d hd
  ι := embQD d hd
  gal := galD d hd
  rho := rhoI
  dims := dimsI
  inv := fun i _ => invI _ i
  hom := homD d hd _

theorem compatD (m : Int) : ∀ a b : Nat, ∀ ha : a < (galD d hd).G.length, ∀ hb : b < (galD d hd).G.length,
    Restricts (embDD d hd) ((galD d hd).G.get ⟨a, ha⟩) ((galD d hd).G.get ⟨b, hb⟩) → MatEqMod m (rhoI a) (rhoI b)
  | 0, 0, _, _, _ => mat_refl _ _
  | 1, 1, _, _, _ => mat_refl _ _
  | 0, 1, _, _, h => Int.noConfusion (h 1 : (2 : Int) = 0) (fun e => Nat.noConfusion e)
  | 1, 0, _, _, h => Int.noConfusion (h 1 : (-2 : Int) = 0)
  | a + 2, _, ha, _, _ => absurd ha (lt2 a)
  | 0, b + 2, _, hb, _ => absurd hb (lt2 b)
  | 1, b + 2, _, hb, _ => absurd hb (lt2 b)

/-- **the quadratic character of ℚ(√d) as an ℓ-adic Galois representation of ℚ**. -/
def rhoQd (ℓ : Nat) : GalRepL NFQ.nfQ ℓ 1 where
  lev := fun k => levD d hd ℓ (k + 1)
  j := fun _ => embDD d hd
  over := fun _ _ => rfl
  compat := fun _ a b ha hb h => compatD d hd _ a b ha hb h

end

end RhoQd

#print axioms RhoQd.embDD
#print axioms RhoQd.homD
#print axioms RhoQd.levD
#print axioms RhoQd.compatD
#print axioms RhoQd.rhoQd
