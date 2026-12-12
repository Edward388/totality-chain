/-
  lang/EmbPick — computed embeddings of the unramified levels (LGL P2d-0, T4, Tr23e-5c). The embedding K_m → K_(m+1)
  of the tower is a function j m, so the root of h̄ in 𝔽_ℓ[y]/(ḡ) and the inverse of h̄' at it are found by search
  over the explicit list of all elements of 𝔽_ℓ[y]/(ḡ) (lang/ElemList), with the decidable zero test zeroB:
      rootT    the first element c with h̄(c) = 0,
      unitT    the first element x with h̄'(rootT) x − 1 = 0.
  If h̄ = (h0 :: hs) ++ [1] and ḡ = (g0 :: gs) ++ [1] are irreducible with deg ḡ = m deg h̄, such a root exists
  (lang/EmbFq) and h̄ is separable (lang/EmbSep), so both searches succeed, and Newton's sequence from them
  (lang/RootLiftU) is a root sequence of the lift of h̄ in ℤ_ℓ[y]/(lift of ḡ):
      RootSeq ℓ (liftL h̄) (liftL ḡ) (embJ j (g0 :: gs) h̄).                                         (emb_explicit)
    first, first_spec, zeroB, zeroB_sound, zeroB_complete, allQ, mem_allQ, rootP, rootT, root_spec, unitP, unitT, unit_spec,
    embJ, emb_explicit
  Lean 4 core plus lang/EmbLift, lang/RootLiftU; proofs by hand (lib_ring), no axioms.
-/
import lang.EmbLift
import lang.RootLiftU

namespace EmbPick

open DetChain
open LibPoly (ev)
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (mk polRing)
open NumField (ZP)
open HenselPoly (derivP)
open AdjRootZ (iota theta)
open PolQuotZ (QT qRing)

/-- the first element of L satisfying p (d if there is none). -/
def first {α : Type} (p : α → Bool) (d : α) : List α → α
  | [] => d
  | x :: L => cond (p x) x (first p d L)

theorem first_spec {α : Type} (p : α → Bool) (d : α) : ∀ L : List α, (Exists fun x => x ∈ L ∧ p x = true) →
    p (first p d L) = true
  | [], ⟨x, hx, _⟩ => (IrrProd.nil_false x hx).elim
  | y :: L, ⟨x, hx, hp⟩ => by
    cases hy : p y with
    | true =>
      show p (cond (p y) y (first p d L)) = true
      rw [hy]
      exact hy
    | false =>
      have e : first p d (y :: L) = first p d L := by
        show cond (p y) y (first p d L) = first p d L
        rw [hy]
        rfl
      rw [e]
      cases hx with
      | head => rw [hy] at hp; exact Bool.noConfusion hp
      | tail _ h2 => exact first_spec p d L ⟨x, h2, hp⟩

section
variable (j : Nat) (gm : List (ZMod.Zp (j + 1)))

/-- the zero test in 𝔽_ℓ[y]/(ḡ). -/
def zeroB (x : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) : Bool := QuotZT.isNil x.1.1

theorem zeroB_sound (x : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hx : zeroB j gm x = true) :
    x = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero := by
  have e1 : x.1 = (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero := by
    apply Subtype.ext
    revert hx
    show QuotZT.isNil x.1.1 = true → _
    cases x.1.1 with
    | nil => intro _; rfl
    | cons _ _ => intro hc; exact Bool.noConfusion hc
  apply Subtype.ext
  show x.1 = PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero
  rw [PolQuotZ.red_short (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero (Nat.zero_le _)]
  exact e1

theorem zeroB_complete (x : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm)
    (hx : x = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero) : zeroB j gm x = true := by
  rw [hx]
  show QuotZT.isNil (PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero).1 = true
  rw [PolQuotZ.red_short (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero (Nat.zero_le _)]
  rfl

/-- all elements of 𝔽_ℓ[y]/(ḡ). -/
def allQ : List (QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) :=
  (ElemList.vecs (FinFac.allZp (j + 1)) gm.length).map (ElemList.qv (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm)

theorem mem_allQ (x : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) : x ∈ allQ j gm :=
  ElemList.all_mem (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm (FinFac.allZp (j + 1)) (FinFac.mem_allZp (j + 1)) x

/-- the root test. -/
def rootP (hb : List (ZMod.Zp (j + 1))) (c : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) : Bool :=
  zeroB j gm (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hb.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) c)

/-- the first root of hb in 𝔽_ℓ[y]/(ḡ). -/
def rootT (hb : List (ZMod.Zp (j + 1))) : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm :=
  first (rootP j gm hb) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero (allQ j gm)

theorem root_spec (hb : List (ZMod.Zp (j + 1)))
    (hc : Exists fun c => ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hb.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) c
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero) :
    ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hb.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero := by
  obtain ⟨c, ec⟩ := hc
  have h1 : rootP j gm hb c = true := zeroB_complete j gm (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hb.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) c) ec
  exact zeroB_sound j gm _ (first_spec (rootP j gm hb) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero (allQ j gm) ⟨c, mem_allQ j gm c, h1⟩)

/-- the unit test. -/
def unitP (hb : List (ZMod.Zp (j + 1))) (x : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) : Bool :=
  zeroB j gm ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)) x) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).neg (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one))

/-- the first inverse of hb'(rootT). -/
def unitT (hb : List (ZMod.Zp (j + 1))) : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm :=
  first (unitP j gm hb) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero (allQ j gm)

theorem unit_spec (hb A C : List (ZMod.Zp (j + 1)))
    (hsep : Ext (ZMod.ring (j + 1)) (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) A hb) (mulR (ZMod.ring (j + 1)) C (derivP (ZMod.ring (j + 1)) hb))) [(ZMod.ring (j + 1)).one])
    (hr : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (hb.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero) :
    (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb))
      (unitT j gm hb) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one := by
  have hu := RootLift.unit_at j gm hb A C hsep (rootT j gm hb) hr
  have h1 : unitP j gm hb (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)) = true :=
    zeroB_complete j gm ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).add ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)) (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb))) ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).neg (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one)) (by rw [hu]; lib_ring)
  have hz := zeroB_sound j gm _ (first_spec (unitP j gm hb) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero (allQ j gm) ⟨_, mem_allQ j gm (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) (C.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb)), h1⟩)
  have e : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul
      (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb))
      (unitT j gm hb) = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).add
      ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).add
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul
          (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb))
          (unitT j gm hb))
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).neg (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one))
      (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one := by
    lib_ring
  rw [e]
  have hz' : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).add
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).mul
          (ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm) ((derivP (ZMod.ring (j + 1)) hb).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).f) (rootT j gm hb))
          (unitT j gm hb))
        ((qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).neg (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).one)
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) gm).zero := hz
  rw [hz']
  lib_ring

/-- the embedding sequence: Newton's sequence of the lift of hb from rootT with unitT. -/
def embJ (hb : List (ZMod.Zp (j + 1))) : Nat → ZP :=
  RootLiftU.rlU j (HenselRed.liftL (j + 1) hb) (rootT j gm hb).1.1 (unitT j gm hb).1.1

end

/-- **the computed embedding of the level h̄ into the level ḡ.** -/
theorem emb_explicit (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (g0 : ZMod.Zp (j + 1)) (gs : List (ZMod.Zp (j + 1)))
    (hirr' : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((g0 :: gs) ++ [(ZMod.ring (j + 1)).one])))
    (m : Nat) (hdeg : gs.length + 1 = (hs.length + 1) * m) :
    AlgClos.RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))
      (HenselRed.liftL (j + 1) ((g0 :: gs) ++ [(ZMod.ring (j + 1)).one])) (embJ j (g0 :: gs) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])) := by
  have hr := root_spec j (g0 :: gs) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]) (EmbFq.emb_fq j hpr h0 hs hirr g0 gs hirr' m hdeg)
  obtain ⟨A, C, hA⟩ := EmbSep.sep_irr j hpr h0 hs hirr
  have hu := unit_spec j (g0 :: gs) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]) A C hA hr
  apply RootLiftU.root_liftU j (g0 :: gs)
  · rw [HenselRed.lift_map, FpFermat.ev_rep]
    exact hr
  · rw [HenselRed.lift_map, FpFermat.ev_rep, FpFermat.ev_rep]
    exact hu

end EmbPick

#print axioms EmbPick.first
#print axioms EmbPick.first_spec
#print axioms EmbPick.zeroB
#print axioms EmbPick.zeroB_sound
#print axioms EmbPick.zeroB_complete
#print axioms EmbPick.allQ
#print axioms EmbPick.mem_allQ
#print axioms EmbPick.rootP
#print axioms EmbPick.rootT
#print axioms EmbPick.root_spec
#print axioms EmbPick.unitP
#print axioms EmbPick.unitT
#print axioms EmbPick.unit_spec
#print axioms EmbPick.embJ
#print axioms EmbPick.emb_explicit
