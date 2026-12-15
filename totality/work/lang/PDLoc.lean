/-
  lang/PDLoc — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the homology side localised to a
  face-closed complex X, the object of the dual Mayer–Vietoris row. A functional F on (r+2)-cochains is local to X
  (Loc) when it only sees the values on X; dualX X r has as cycles the local functionals killing every coboundary
  and as boundaries the local functionals vanishing on every cocycle on X (lang/PDHom.dualH read inside X). Then
      ⟨ψ, γ⟩ only depends on ψ on X for γ supported in X                                         (ev_supp)
      capX : coc X (p+1) → dualX X r,   φ ↦ (ψ ↦ ⟨ψ, γ ∩_(p+1) φ⟩)                             (capX)
  sends cochains to local functionals (cap_loc, lang/MVCap.cap_supp), cocycles on X to cycles (lang/PDHom.mz_cap)
  and coboundaries on X to boundaries, now against cocycles on X only (mb_loc: lib/CapCohom.cap_cobd and ev_supp),
  and for X ⊆ Y the identity on functionals is a map dualX X r → dualX Y r (incl), the maps of the dual row.
    ev_supp, Loc, loc_add, loc_neg, dualX, cap_loc, mb_loc, capX, incl
  Lean 4 core plus lang/PDHom; proofs by hand (lib_ring), no axioms.
-/
import lang.PDHom
import lib.RingTac

namespace PDLoc

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap FiveLemF

section
variable {R : Type} (K : CRing R)

/-- **a chain supported in X only sees cochains on X.** -/
theorem ev_supp (X : List Nat → Bool) (ψ ψ' : List Nat → R) (h : ∀ σ, X σ = true → ψ σ = ψ' σ) :
    ∀ γ : Chn R, SuppIn X γ → ev K ψ γ = ev K ψ' γ
  | [], _ => rfl
  | e :: γ, hs => by
    rw [ev_cons, ev_cons, h e.1 hs.1, ev_supp X ψ ψ' h γ hs.2]

/-- a functional on cochains that only sees the values on X. -/
def Loc (X : List Nat → Bool) (F : (List Nat → R) → R) : Prop :=
  ∀ ψ ψ' : List Nat → R, (∀ σ, X σ = true → ψ σ = ψ' σ) → F ψ = F ψ'

theorem loc_add (X : List Nat → Bool) (a b : (List Nat → R) → R) (ha : Loc X a) (hb : Loc X b) :
    Loc X (fun d => K.add (a d) (b d)) := fun ψ ψ' h => by
  show K.add (a ψ) (b ψ) = K.add (a ψ') (b ψ')
  rw [ha ψ ψ' h, hb ψ ψ' h]

theorem loc_neg (X : List Nat → Bool) (a : (List Nat → R) → R) (ha : Loc X a) :
    Loc X (fun d => K.neg (a d)) := fun ψ ψ' h => by
  show K.neg (a ψ) = K.neg (a ψ')
  rw [ha ψ ψ' h]

/-- **the homology of X read through cochains on X.** -/
def dualX (X : List Nat → Bool) (r : Nat) : SQ K (List Nat → R) where
  Z := fun F => Loc X F ∧ ∀ θ : List Nat → R, F (cob K (r + 1) θ) = K.zero
  Bd := fun F => Loc X F ∧ ∀ ψ : List Nat → R, CocOn K X (r + 1 + 1) ψ → F ψ = K.zero
  zadd := fun a b ha hb => ⟨loc_add K X a b ha.1 hb.1, fun θ => by
    show K.add (a (cob K (r + 1) θ)) (b (cob K (r + 1) θ)) = K.zero
    rw [ha.2 θ, hb.2 θ]
    lib_ring⟩
  zneg := fun a ha => ⟨loc_neg K X a ha.1, fun θ => by
    show K.neg (a (cob K (r + 1) θ)) = K.zero
    rw [ha.2 θ]
    lib_ring⟩
  badd := fun a b ha hb => ⟨loc_add K X a b ha.1 hb.1, fun ψ hψ => by
    show K.add (a ψ) (b ψ) = K.zero
    rw [ha.2 ψ hψ, hb.2 ψ hψ]
    lib_ring⟩
  bneg := fun a ha => ⟨loc_neg K X a ha.1, fun ψ hψ => by
    show K.neg (a ψ) = K.zero
    rw [ha.2 ψ hψ]
    lib_ring⟩
  bext := fun a b h ha => ⟨fun ψ ψ' hh => by
      rw [← h ψ, ← h ψ']
      exact ha.1 ψ ψ' hh,
    fun ψ hψ => by
      rw [← h ψ]
      exact ha.2 ψ hψ⟩

/-- the cap product with a chain in X is local to X. -/
theorem cap_loc (X : List Nat → Bool) (hX : Closed X) (p : Nat) (γ : Chn R) (hS : SuppIn X γ) (φ : List Nat → R) :
    Loc X (fun ψ => ev K ψ (capc K p φ γ)) := fun ψ ψ' h =>
  ev_supp K X ψ ψ' h _ (cap_supp K X hX p φ γ hS)

/-- **coboundaries on X go to boundaries of X**: ⟨ψ, γ ∩ φ⟩ = 0 for φ = δθ on X and ψ a cocycle on X. -/
theorem mb_loc (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + (r + 1)) γ) = K.zero) (φ θ : List Nat → R)
    (hθ : ∀ τ, X τ = true → φ τ = cob K (p + 1) θ τ) (ψ : List Nat → R) (hψ : CocOn K X (r + 1 + 1) ψ) :
    ev K ψ (capc K (p + 1) φ γ) = K.zero := by
  rw [cap_restr K X hX (p + 1) φ (cob K (p + 1) θ) hθ γ hS, LibCapCohom.cap_cobd K p (r + 1) θ γ hγ ψ,
    ev_supp K X (cob K (r + 1 + 1) ψ) (fun _ => K.zero) hψ _ (cap_supp K X hX p θ γ hS),
    LibCapCohom.ev_zero_of K (fun _ => K.zero) (fun _ => rfl)]
  lib_ring

/-- **the cap product with a cycle in X as a map into the homology of X.** -/
def capX (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + (r + 1)) γ) = K.zero) :
    Hom (MVRow.coc K X (p + 1)) (dualX K X r) where
  f := fun φ ψ => ev K ψ (capc K (p + 1) φ γ)
  add := fun a b ψ => PDHom.cap_add K (p + 1) a b ψ γ
  neg := fun a ψ => PDHom.cap_neg K (p + 1) a ψ γ
  mz := fun φ hφ => ⟨cap_loc K X hX (p + 1) γ hS φ, fun θ => PDHom.mz_cap K X hX p r γ hS hγ φ hφ θ⟩
  mb := fun φ hφ => ⟨cap_loc K X hX (p + 1) γ hS φ, fun ψ hψ => by
    obtain ⟨θ, hθ⟩ := hφ
    exact mb_loc K X hX p r γ hS hγ φ θ hθ ψ hψ⟩

/-- **for X ⊆ Y, functionals on X are functionals on Y** (the maps of the dual row). -/
def incl (X Y : List Nat → Bool) (hXY : ∀ σ, X σ = true → Y σ = true) (r : Nat) :
    Hom (dualX K X r) (dualX K Y r) where
  f := fun F => F
  add := fun _ _ _ => rfl
  neg := fun _ _ => rfl
  mz := fun _ hF => ⟨fun ψ ψ' h => hF.1 ψ ψ' (fun σ hσ => h σ (hXY σ hσ)), hF.2⟩
  mb := fun _ hF => ⟨fun ψ ψ' h => hF.1 ψ ψ' (fun σ hσ => h σ (hXY σ hσ)),
    fun ψ hψ => hF.2 ψ (fun τ hτ => hψ τ (hXY τ hτ))⟩

end

end PDLoc

#print axioms PDLoc.ev_supp
#print axioms PDLoc.Loc
#print axioms PDLoc.loc_add
#print axioms PDLoc.loc_neg
#print axioms PDLoc.dualX
#print axioms PDLoc.cap_loc
#print axioms PDLoc.mb_loc
#print axioms PDLoc.capX
#print axioms PDLoc.incl
