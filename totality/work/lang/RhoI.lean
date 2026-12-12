/-
  lang/RhoI — the character χ₋₄ of Gal(ℚ(i)/ℚ) as an ℓ-adic Galois representation (P1d3a): at every level
  L_k = ℚ(i), ρ(id) = (1), ρ(conj) = (−1), and the transition maps are the identity embedding ℚ(i) → ℚ(i).
  Compositions and restrictions among {id, conj} are decided by evaluating at i (the false cases give ±2i ≠ 0).
    ev_of_zero          ZeroIn (y² + 1) p ⇒ ev p = 0
    comp_snd, restr_snd the imaginary part of the evaluated composition / restriction condition is 0
    rhoI                ρ(0) = (1), ρ(1) = (−1)
    mat_refl, mem1      MatEqMod m A A; rows of a one-row matrix
    levI                the level representation Gal(ℚ(i)/ℚ) → GL_1(ℤ/ℓ^(k+1))
    embII               the identity embedding ℚ(i) → ℚ(i)
    rhoChi4             the GalRepL ℚ ℓ 1
  Lean 4 core plus lang/AutI2, lang/GalRep; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.AutI2
import lang.GalRep

namespace RhoI

open NumField ZPDeg3 GaussEv GalFin GalRep NFQ AutI2

theorem ev_of_zero (p : ZP) (h : ZeroIn fI p) : ev p = (0, 0) :=
  match ZPRed3.zero_dvd fI p rfl h with
  | ⟨q, hq⟩ => ev_dvd p q hq

theorem comp_snd {σ τ ρ : Aut nfI} (h : IsComp σ τ ρ) :
    (ev (addZ (scZ (Int.ofNat (compND σ τ).2) ρ.s) (negZ (scZ (Int.ofNat ρ.d) (compND σ τ).1)))).2 = 0 :=
  congrArg Prod.snd (ev_of_zero _ h)

/-- the identity embedding ℚ(i) → ℚ(i). -/
def embII : Emb nfI nfI := ⟨[0, 1], 1, Nat.le_refl 1, AutI.zero_of_ev _ rfl⟩

theorem restr_snd {σ τ : Aut nfI} (h : Restricts embII σ τ) :
    (ev (addZ (scZ ((Int.ofNat embII.d) ^ (τ.s.length - 1) * Int.ofNat τ.d) (hcomp embII.e σ.s (Int.ofNat σ.d)))
      (negZ (scZ ((Int.ofNat σ.d) ^ (embII.e.length - 1) * Int.ofNat embII.d)
        (hcomp τ.s embII.e (Int.ofNat embII.d)))))).2 = 0 :=
  congrArg Prod.snd (ev_of_zero _ h)

/-- ρ(id) = (1), ρ(conj) = (−1). -/
def rhoI : Nat → Mat
  | 0 => [[1]]
  | 1 => [[-1]]
  | _ + 2 => [[1]]

theorem mat_refl (m : Int) (A : Mat) : MatEqMod m A A := ⟨rfl, fun _ _ => ⟨0, by lib_int⟩⟩

theorem mem1 {x r : List Int} (h : r ∈ [x]) : r.length = x.length := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

theorem dimsI : ∀ i, SqDims 1 (rhoI i)
  | 0 => ⟨rfl, fun _ h => mem1 h⟩
  | 1 => ⟨rfl, fun _ h => mem1 h⟩
  | _ + 2 => ⟨rfl, fun _ h => mem1 h⟩

theorem invI (m : Int) : ∀ i, Exists fun B : Mat => SqDims 1 B ∧
    MatEqMod m (mmI 1 (rhoI i) B) (GalRep.idI 1) ∧ MatEqMod m (mmI 1 B (rhoI i)) (GalRep.idI 1)
  | 0 => ⟨rhoI 0, dimsI 0, mat_refl _ _, mat_refl _ _⟩
  | 1 => ⟨rhoI 1, dimsI 1, mat_refl _ _, mat_refl _ _⟩
  | i + 2 => ⟨rhoI (i + 2), dimsI (i + 2), mat_refl _ _, mat_refl _ _⟩

theorem homI (m : Int) : ∀ a b c : Nat, ∀ ha : a < galI.G.length, ∀ hb : b < galI.G.length,
    ∀ hc : c < galI.G.length, IsComp (galI.G.get ⟨a, ha⟩) (galI.G.get ⟨b, hb⟩) (galI.G.get ⟨c, hc⟩) →
      MatEqMod m (rhoI c) (mmI 1 (rhoI a) (rhoI b))
  | 0, 0, 0, _, _, _, _ => mat_refl _ _
  | 0, 0, 1, _, _, _, h => Int.noConfusion (comp_snd h)
  | 0, 1, 0, _, _, _, h => Int.noConfusion (comp_snd h) (fun e => Nat.noConfusion e)
  | 0, 1, 1, _, _, _, _ => mat_refl _ _
  | 1, 0, 0, _, _, _, h => Int.noConfusion (comp_snd h) (fun e => Nat.noConfusion e)
  | 1, 0, 1, _, _, _, _ => mat_refl _ _
  | 1, 1, 0, _, _, _, _ => mat_refl _ _
  | 1, 1, 1, _, _, _, h => Int.noConfusion (comp_snd h)
  | a + 2, _, _, ha, _, _, _ => absurd ha (lt2 a)
  | 0, b + 2, _, _, hb, _, _ => absurd hb (lt2 b)
  | 1, b + 2, _, _, hb, _, _ => absurd hb (lt2 b)
  | 0, 0, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 0, 1, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 1, 0, c + 2, _, _, hc, _ => absurd hc (lt2 c)
  | 1, 1, c + 2, _, _, hc, _ => absurd hc (lt2 c)

/-- **the level representation** Gal(ℚ(i)/ℚ) → GL_1(ℤ/ℓ^k). -/
def levI (ℓ k : Nat) : LevelRep nfQ ℓ 1 k where
  L := nfI
  ι := embQI
  gal := galI
  rho := rhoI
  dims := dimsI
  inv := fun i _ => invI _ i
  hom := homI _

theorem compatI (m : Int) : ∀ a b : Nat, ∀ ha : a < galI.G.length, ∀ hb : b < galI.G.length,
    Restricts embII (galI.G.get ⟨a, ha⟩) (galI.G.get ⟨b, hb⟩) → MatEqMod m (rhoI a) (rhoI b)
  | 0, 0, _, _, _ => mat_refl _ _
  | 1, 1, _, _, _ => mat_refl _ _
  | 0, 1, _, _, h => Int.noConfusion (restr_snd h) (fun e => Nat.noConfusion e)
  | 1, 0, _, _, h => Int.noConfusion (restr_snd h)
  | a + 2, _, ha, _, _ => absurd ha (lt2 a)
  | 0, b + 2, _, hb, _ => absurd hb (lt2 b)
  | 1, b + 2, _, hb, _ => absurd hb (lt2 b)

/-- **χ₋₄ as an ℓ-adic Galois representation of ℚ**. -/
def rhoChi4 (ℓ : Nat) : GalRepL nfQ ℓ 1 where
  lev := fun k => levI ℓ (k + 1)
  j := fun _ => embII
  over := fun _ => AutI.zero_of_ev _ rfl
  compat := fun _ a b ha hb h => compatI _ a b ha hb h

end RhoI

#print axioms RhoI.ev_of_zero
#print axioms RhoI.comp_snd
#print axioms RhoI.embII
#print axioms RhoI.restr_snd
#print axioms RhoI.rhoI
#print axioms RhoI.mat_refl
#print axioms RhoI.mem1
#print axioms RhoI.dimsI
#print axioms RhoI.invI
#print axioms RhoI.homI
#print axioms RhoI.levI
#print axioms RhoI.compatI
#print axioms RhoI.rhoChi4
