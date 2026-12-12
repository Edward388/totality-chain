/-
  T194 (classifying topos), part 86. found/Gt86 — natural isomorphisms of
  functors C_T → Sh(D, K) transport the associated structures: if F ≅ G
  then N_F ≅ N_G; isomorphisms of structures compose and invert.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt85

namespace Found

namespace Gt

open Sh

/-- a natural isomorphism of functors into sheaves -/
structure FIso {C D : ECat.{0, 0}} {K : GTop D} (F G : EFun C (ShCat K)) where
  to : (A : C.Ob) → PNat (F.obj A).1 (G.obj A).1
  fr : (A : C.Ob) → PNat (G.obj A).1 (F.obj A).1
  tf : ∀ A c x, ((G.obj A).1.obj c).eqv ((to A).app c ((fr A).app c x)) x
  ft : ∀ A c x, ((F.obj A).1.obj c).eqv ((fr A).app c ((to A).app c x)) x
  nat : ∀ {A B} (u : C.Hom A B) c x,
    ((G.obj B).1.obj c).eqv ((to B).app c ((F.map u).app c x)) ((G.map u).app c ((to A).app c x))

theorem FIso.nat_fr {C D : ECat.{0, 0}} {K : GTop D} {F G : EFun C (ShCat K)} (φ : FIso F G) {A B : C.Ob}
    (u : C.Hom A B) (c : D.Ob) (y : ((G.obj A).1.obj c).car) :
    ((F.obj B).1.obj c).eqv ((φ.fr B).app c ((G.map u).app c y)) ((F.map u).app c ((φ.fr A).app c y)) :=
  ((F.obj B).1.obj c).trans ((φ.fr B).app_eqv c ((G.map u).app_eqv c ((G.obj A).1.obj c |>.symm (φ.tf A c y))))
    (((F.obj B).1.obj c).trans ((φ.fr B).app_eqv c ((G.obj B).1.obj c |>.symm (φ.nat u c _))) (φ.ft B c _))

def FIso.symm {C D : ECat.{0, 0}} {K : GTop D} {F G : EFun C (ShCat K)} (φ : FIso F G) : FIso G F where
  to := φ.fr
  fr := φ.to
  tf := φ.ft
  ft := φ.tf
  nat u c y := φ.nat_fr u c y

def SIso.trans {D : ECat.{0, 0}} {M M' M'' : @GStr D} (a : SIso M M') (b : SIso M' M'') : SIso M M'' where
  fwd := compN a.fwd b.fwd
  bwd := compN b.bwd a.bwd
  fb c x := (M.P.obj c).trans (a.bwd.app_eqv c (b.fb c _)) (a.fb c x)
  bf c y := (M''.P.obj c).trans (b.fwd.app_eqv c (a.bf c _)) (b.bf c y)
  rel_fwd R c l h := M''.rel_resp R c _ _ (by rw [lmap_lmap]; exact leq_refl M''.P _) (b.rel_fwd R c _ (a.rel_fwd R c l h))
  rel_bwd R c l h := M.rel_resp R c _ _ (by rw [lmap_lmap]; exact leq_refl M.P _) (a.rel_bwd R c _ (b.rel_bwd R c l h))

section N

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D)

theorem rel_transport {F G : EFun (SynCat T) (ShCat K)} (φ : FIso F G) (R : Nat) (c : D.Ob)
    (l : List (((F.obj U1).1.obj c).car)) (h : relF T K F R c l) : relF T K G R c (lmapG ((φ.to U1).app c) l) :=
  cov_mono K h (fun d g ⟨m, E, ρ, e, hm, h1, s⟩ => by
    refine ⟨m, E, ρ, (φ.to E).app d e, hm.trans (len_lmapG _ l).symm, ?_, s⟩
    have hAB : LEq (G.obj U1).1 d (elsL T K G ρ m ((φ.to E).app d e))
        (lmapG (fun i => (φ.to U1).app d ((F.map (ρ i)).app d e)) (rangeG m)) :=
      leq_of_mem (G.obj U1).1 _ _ _ (fun i _ => ((G.obj U1).1.obj d).symm (φ.nat (ρ i) d e))
    have eBC : lmapG (fun i => (φ.to U1).app d ((F.map (ρ i)).app d e)) (rangeG m) =
        lmapG ((φ.to U1).app d) (elsL T K F ρ m e) := (lmap_lmap _ _ _).symm
    rw [eBC] at hAB
    exact leq_trans _ _ _ _ hAB (leq_trans _ _ _ _ (leq_app (φ.to U1) _ _ h1) (leq_nat (φ.to U1) g l)))

/-- isomorphic functors have isomorphic structures -/
def nf_fiso {F G : EFun (SynCat T) (ShCat K)} (φ : FIso F G) : SIso (NFStr T K F) (NFStr T K G) where
  fwd := φ.to U1
  bwd := φ.fr U1
  fb c x := φ.ft U1 c x
  bf c y := φ.tf U1 c y
  rel_fwd R c l h := rel_transport T K φ R c l h
  rel_bwd R c l h := rel_transport T K φ.symm R c l h

end N

end Gt

end Found

#print axioms Found.Gt.FIso.nat_fr
#print axioms Found.Gt.FIso.symm
#print axioms Found.Gt.SIso.trans
#print axioms Found.Gt.rel_transport
#print axioms Found.Gt.nf_fiso
