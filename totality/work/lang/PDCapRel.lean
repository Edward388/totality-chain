/-
  lang/PDCapRel — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the cap product with a relative
  cycle as a map into relative homology, the vertical maps of the ladder between the cochain Mayer–Vietoris row
  (lang/MVRow) and the dual row of lang/PDSplit. For a chain γ in X whose boundary lies in Y (a cycle of (X, Y)),
  φ ↦ (ψ ↦ ⟨ψ, γ ∩ φ⟩) sends cocycles on X to cycles of (X, Y) and coboundaries to boundaries (capR):
      ⟨δθ, γ ∩ φ⟩ = sg · ⟨θ, ∂γ ∩ φ⟩            for φ a cocycle on X                              (cob_cap)
      ⟨ψ, γ ∩ δθ⟩ + sg ⟨δψ, γ ∩ θ⟩ = ⟨ψ, ∂γ ∩ θ⟩                                                  (bd_split)
  so the boundary of the class of γ ∩ φ is sg · (∂γ ∩ φ) (the sign of the dif/bdy square, checked numerically in
  work/data/sc/ladder_check.py) and the class of γ ∩ δθ is local to Y up to a coboundary.
    lin_ev, lin_smul, cob_cap, loc_cob, bd_split, loc_g, lin_g, capR
  Lean 4 core plus lang/PDRel; proofs by hand (lib_ring), no axioms.
-/
import lang.PDRel
import lib.RingTac

namespace PDCapRel

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap FiveLemF PDLoc PDRel

section
variable {R : Type} (K : CRing R)

/-- evaluation on a fixed chain is linear. -/
theorem lin_ev (c : Chn R) : Lin K (fun ψ => ev K ψ c) :=
  ⟨fun a b => ev_add K a b c, fun x a => ev_mul K x a c⟩

theorem lin_smul (c : R) (F : (List Nat → R) → R) (hF : Lin K F) : Lin K (fun ψ => K.mul c (F ψ)) :=
  ⟨fun a b => by
    show K.mul c (F (fun σ => K.add (a σ) (b σ))) = K.add (K.mul c (F a)) (K.mul c (F b))
    rw [hF.1 a b]
    lib_ring,
   fun x a => by
    show K.mul c (F (fun σ => K.mul x (a σ))) = K.mul x (K.mul c (F a))
    rw [hF.2 x a]
    lib_ring⟩

/-- **the boundary of γ ∩ φ for a cocycle φ on X**: ⟨δθ, γ ∩ φ⟩ = sg · ⟨θ, ∂γ ∩ φ⟩. -/
theorem cob_cap (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (φ : List Nat → R) (hφ : CocOn K X (p + 1 + 1) φ) (θ : List Nat → R) :
    ev K (cob K (r + 1) θ) (capc K (p + 1) φ γ)
      = K.mul (sg K (p + 1)) (ev K θ (capc K (p + 1) φ (bdc K (p + 1 + (r + 1)) γ))) := by
  rw [← ev_bd]
  have h := cap_bd K (p + 1) r φ θ γ
  have h2 : ev K θ (capc K (p + 1 + 1) (cob K (p + 1 + 1) φ) γ) = K.zero := by
    rw [cap_restr K X hX (p + 1 + 1) (cob K (p + 1 + 1) φ) (fun _ => K.zero) (fun σ hσ => hφ σ hσ) γ hS]
    exact PDHom.ev_cap_zero K _ θ γ
  rw [h2, show p + 1 + 1 + r = p + 1 + (r + 1) from Nat.succ_add (p + 1) r] at h
  rw [LibCapCohom.cancel_sg K h]
  unfold sub
  lib_ring

/-- **cocycles go to relative cycles**: θ ↦ ⟨δθ, γ ∩ φ⟩ is local to Y when ∂γ lies in Y. -/
theorem loc_cob (X Y : List Nat → Bool) (hX : Closed X) (hY : Closed Y) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) (φ : List Nat → R) (hφ : CocOn K X (p + 1 + 1) φ) :
    Loc Y (fun θ => ev K (cob K (r + 1) θ) (capc K (p + 1) φ γ)) := fun θ θ' h => by
  show ev K (cob K (r + 1) θ) (capc K (p + 1) φ γ) = ev K (cob K (r + 1) θ') (capc K (p + 1) φ γ)
  rw [cob_cap K X hX p r γ hS φ hφ θ, cob_cap K X hX p r γ hS φ hφ θ',
    ev_supp K Y θ θ' h _ (cap_supp K Y hY (p + 1) φ _ hbd)]

/-- **γ ∩ δθ up to the coboundary of γ ∩ θ is ∂γ ∩ θ.** -/
theorem bd_split (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (φ θ' : List Nat → R) (hθ : ∀ τ, X τ = true → φ τ = cob K (p + 1) θ' τ) (ψ : List Nat → R) :
    K.add (ev K ψ (capc K (p + 1) φ γ)) (K.neg (K.neg (K.mul (sg K p) (ev K (cob K (r + 1 + 1) ψ) (capc K p θ' γ)))))
      = ev K ψ (capc K p θ' (bdc K (p + 1 + (r + 1)) γ)) := by
  have h := cap_bd K p (r + 1) θ' ψ γ
  rw [ev_bd] at h
  rw [cap_restr K X hX (p + 1) φ (cob K (p + 1) θ') hθ γ hS, h]
  unfold sub
  lib_ring

/-- the correcting functional χ ↦ −sg ⟨χ, γ ∩ θ⟩ is local to X. -/
theorem loc_g (X : List Nat → Bool) (hX : Closed X) (p : Nat) (γ : Chn R) (hS : SuppIn X γ) (θ' : List Nat → R) :
    Loc X (fun χ => K.neg (K.mul (sg K p) (ev K χ (capc K p θ' γ)))) := fun χ χ' h => by
  show K.neg (K.mul (sg K p) (ev K χ (capc K p θ' γ))) = K.neg (K.mul (sg K p) (ev K χ' (capc K p θ' γ)))
  rw [ev_supp K X χ χ' h _ (cap_supp K X hX p θ' γ hS)]

theorem lin_g (p : Nat) (γ : Chn R) (θ' : List Nat → R) :
    Lin K (fun χ => K.neg (K.mul (sg K p) (ev K χ (capc K p θ' γ)))) :=
  lin_neg K _ (lin_smul K (sg K p) _ (lin_ev K _))

/-- **the cap product with a cycle of (X, Y) as a map into the homology of (X, Y).** -/
def capR (X Y : List Nat → Bool) (hX : Closed X) (hY : Closed Y) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) :
    Hom (MVRow.coc K X (p + 1)) (rel K X Y (r + 1)) where
  f := fun φ ψ => ev K ψ (capc K (p + 1) φ γ)
  add := fun a b ψ => PDHom.cap_add K (p + 1) a b ψ γ
  neg := fun a ψ => PDHom.cap_neg K (p + 1) a ψ γ
  mz := fun φ hφ => ⟨⟨lin_ev K _, cap_loc K X hX (p + 1) γ hS φ⟩, loc_cob K X Y hX hY p r γ hS hbd φ hφ⟩
  mb := fun φ hφ => by
    obtain ⟨θ', hθ⟩ := hφ
    exact ⟨⟨lin_ev K _, cap_loc K X hX (p + 1) γ hS φ⟩,
      fun χ => K.neg (K.mul (sg K p) (ev K χ (capc K p θ' γ))), ⟨lin_g K p γ θ', loc_g K X hX p γ hS θ'⟩,
      loc_ext Y (fun ψ => ev K ψ (capc K p θ' (bdc K (p + 1 + (r + 1)) γ))) _
        (fun ψ => (bd_split K X hX p r γ hS φ θ' hθ ψ).symm)
        (fun ψ ψ' h => ev_supp K Y ψ ψ' h _ (cap_supp K Y hY p θ' _ hbd))⟩

end

end PDCapRel

#print axioms PDCapRel.lin_ev
#print axioms PDCapRel.lin_smul
#print axioms PDCapRel.cob_cap
#print axioms PDCapRel.loc_cob
#print axioms PDCapRel.bd_split
#print axioms PDCapRel.loc_g
#print axioms PDCapRel.lin_g
#print axioms PDCapRel.capR
