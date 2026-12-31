/-
  T194 (classifying topos), part 73. found/Gt73 — Diaconescu, second half:
  the tensor presheaf P ⊗ F for a presheaf P on C and a flat functor
  F : C → Sh(D, K): triples (A, p ∈ P(A), x ∈ F(A)(c)), two triples being
  equivalent when, locally, they come from one triple along arrows
  u, v (F(u)z ≈ x, F(v)z ≈ x', P(u)p ≈ P(v)p'). Flatness makes this an
  equivalence relation.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt72

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K)) (P : Psh.{0, 0, 0} C)

/-- chaining two factorizations, for any functor into sheaves -/
theorem fcmp {E E1 E3 : C.Ob} (w1 : C.Hom E1 E) (u : C.Hom E3 E1) {c d d' : D.Ob}
    (g : D.Hom d c) (g' : D.Hom d' d) {e : ((F.obj E).1.obj c).car} {e1 : ((F.obj E1).1.obj d).car}
    {e3 : ((F.obj E3).1.obj d').car} (h1 : ((F.obj E).1.obj d).eqv ((F.map w1).app d e1) ((F.obj E).1.map g e))
    (h3 : ((F.obj E1).1.obj d').eqv ((F.map u).app d' e3) ((F.obj E1).1.map g' e1)) :
    ((F.obj E).1.obj d').eqv ((F.map (C.comp u w1)).app d' e3) ((F.obj E).1.map (D.comp g' g) e) :=
  ((F.obj E).1.obj d').trans (F.map_comp u w1 d' e3) (((F.obj E).1.obj d').trans ((F.map w1).app_eqv d' h3)
    (((F.obj E).1.obj d').trans ((F.map w1).nat g' e1) (((F.obj E).1.obj d').trans ((F.obj E).1.map_eqv g' h1)
      (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g' g e)))))

structure Tri (c : D.Ob) where
  A : C.Ob
  p : (P.obj A).car
  x : ((F.obj A).1.obj c).car

def EqS {c : D.Ob} (t t' : Tri K F P c) : Sieve D c where
  S := fun {d} g => ∃ (E : C.Ob) (u : C.Hom E t.A) (v : C.Hom E t'.A) (z : ((F.obj E).1.obj d).car),
    ((F.obj t.A).1.obj d).eqv ((F.map u).app d z) ((F.obj t.A).1.map g t.x) ∧
    ((F.obj t'.A).1.obj d).eqv ((F.map v).app d z) ((F.obj t'.A).1.map g t'.x) ∧
    (P.obj E).eqv (P.map u t.p) (P.map v t'.p)
  resp := fun h ⟨E, u, v, z, h1, h2, h3⟩ => ⟨E, u, v, z, ((F.obj t.A).1.obj _).trans h1 ((F.obj t.A).1.map_resp _ h),
    ((F.obj t'.A).1.obj _).trans h2 ((F.obj t'.A).1.map_resp _ h), h3⟩
  stable := fun {_ _} {g} ⟨E, u, v, z, h1, h2, h3⟩ k => ⟨E, u, v, (F.obj E).1.map k z,
    ((F.obj t.A).1.obj _).trans ((F.map u).nat k z) (((F.obj t.A).1.obj _).trans ((F.obj t.A).1.map_eqv k h1)
      (((F.obj t.A).1.obj _).symm ((F.obj t.A).1.map_comp k g _))),
    ((F.obj t'.A).1.obj _).trans ((F.map v).nat k z) (((F.obj t'.A).1.obj _).trans ((F.obj t'.A).1.map_eqv k h2)
      (((F.obj t'.A).1.obj _).symm ((F.obj t'.A).1.map_comp k g _))), h3⟩

def LocEq {c : D.Ob} (t t' : Tri K F P c) : Prop := K.cov (EqS K F P t t')

theorem locEq_refl {c : D.Ob} (t : Tri K F P c) : LocEq K F P t t :=
  cov_mono K (K.top c) (fun _ g _ => ⟨t.A, C.id t.A, C.id t.A, (F.obj t.A).1.map g t.x, F.map_id t.A _ _,
    F.map_id t.A _ _, (P.obj t.A).refl _⟩)

theorem locEq_symm {c : D.Ob} {t t' : Tri K F P c} (h : LocEq K F P t t') : LocEq K F P t' t :=
  cov_mono K h (fun _ _ ⟨E, u, v, z, h1, h2, h3⟩ => ⟨E, v, u, z, h2, h1, (P.obj E).symm h3⟩)

theorem locEq_trans (hF : FlatF K F) {c : D.Ob} {t t' t'' : Tri K F P c} (h : LocEq K F P t t')
    (h' : LocEq K F P t' t'') : LocEq K F P t t'' := by
  refine K.trans (cov_meet K h h') (fun d g ⟨⟨E1, u1, v1, z1, a1, b1, c1⟩, ⟨E2, u2, v2, z2, a2, b2, c2⟩⟩ => ?_)
  refine K.trans (hF.pair z1 z2) (fun d' g' ⟨E3, a, b, z3, ha, hb⟩ => ?_)
  let PA' := (F.obj t'.A).1
  have q1 : (PA'.obj d).eqv ((F.map v1).app d z1) ((F.map u2).app d z2) := (PA'.obj d).trans b1 ((PA'.obj d).symm a2)
  have q2 : (PA'.obj d').eqv ((F.map (C.comp a v1)).app d' z3) (PA'.map g' ((F.map v1).app d z1)) :=
    (PA'.obj d').trans (F.map_comp a v1 d' z3) ((PA'.obj d').trans ((F.map v1).app_eqv d' ha) ((F.map v1).nat g' z1))
  have q3 : (PA'.obj d').eqv ((F.map (C.comp b u2)).app d' z3) (PA'.map g' ((F.map u2).app d z2)) :=
    (PA'.obj d').trans (F.map_comp b u2 d' z3) ((PA'.obj d').trans ((F.map u2).app_eqv d' hb) ((F.map u2).nat g' z2))
  have m : (PA'.obj d').eqv ((F.map (C.comp a v1)).app d' z3) ((F.map (C.comp b u2)).app d' z3) :=
    (PA'.obj d').trans q2 ((PA'.obj d').trans (PA'.map_eqv g' q1) ((PA'.obj d').symm q3))
  refine cov_mono K (hF.eqz _ _ z3 m) (fun d'' g'' ⟨E4, w, z4, hw, hz⟩ => ⟨E4, C.comp w (C.comp a u1),
    C.comp w (C.comp b v2), z4, ?_, ?_, ?_⟩)
  · exact ((F.obj t.A).1.obj d'').trans (fcmp K F (C.comp a u1) w (D.comp g' g) g'' (fcmp K F u1 a g g' a1 ha) hz)
      ((F.obj t.A).1.map_resp _ (D.hsymm (D.assoc g'' g' g)))
  · exact ((F.obj t''.A).1.obj d'').trans (fcmp K F (C.comp b v2) w (D.comp g' g) g'' (fcmp K F v2 b g g' b2 hb) hz)
      ((F.obj t''.A).1.map_resp _ (D.hsymm (D.assoc g'' g' g)))
  · let PE := P.obj E4
    exact PE.trans (P.map_comp w _ _) (PE.trans (P.map_eqv w (P.map_comp a u1 _)) (PE.trans
      (P.map_eqv w (P.map_eqv a c1)) (PE.trans (P.map_eqv w ((P.obj E3).symm (P.map_comp a v1 _)))
        (PE.trans (PE.symm (P.map_comp w _ _)) (PE.trans (P.map_resp _ hw) (PE.trans (P.map_comp w _ _)
          (PE.trans (P.map_eqv w (P.map_comp b u2 _)) (PE.trans (P.map_eqv w (P.map_eqv b c2))
            (PE.trans (P.map_eqv w ((P.obj E3).symm (P.map_comp b v2 _))) (PE.symm (P.map_comp w _ _)))))))))))

/-- restricting an EqS witness -/
theorem eqS_pull {c d : D.Ob} (f : D.Hom d c) (t t' : Tri K F P c) {e : D.Ob} (g : D.Hom e d)
    (h : (EqS K F P t t').S (D.comp g f)) :
    (EqS K F P ⟨t.A, t.p, (F.obj t.A).1.map f t.x⟩ ⟨t'.A, t'.p, (F.obj t'.A).1.map f t'.x⟩).S g :=
  match h with
  | ⟨E, u, v, z, h1, h2, h3⟩ => ⟨E, u, v, z, ((F.obj t.A).1.obj e).trans h1 ((F.obj t.A).1.map_comp g f t.x),
      ((F.obj t'.A).1.obj e).trans h2 ((F.obj t'.A).1.map_comp g f t'.x), h3⟩

/-- the tensor presheaf P ⊗ F -/
def TensP (hF : FlatF K F) : Psh.{0, 0, 0} D where
  obj c := ⟨Tri K F P c, LocEq K F P, locEq_refl K F P, fun h => locEq_symm K F P h,
    fun h k => locEq_trans K F P hF h k⟩
  map f t := ⟨t.A, t.p, (F.obj t.A).1.map f t.x⟩
  map_eqv f t t' h := cov_mono K (K.pull f h) (fun _ g hg => eqS_pull K F P f t t' g hg)
  map_resp t h := cov_mono K (K.top _) (fun _ g _ => ⟨t.A, C.id t.A, C.id t.A, (F.obj t.A).1.map g ((F.obj t.A).1.map _ t.x),
    F.map_id t.A _ _, ((F.obj t.A).1.obj _).trans (F.map_id t.A _ _) ((F.obj t.A).1.map_eqv g ((F.obj t.A).1.map_resp t.x h)),
    (P.obj t.A).refl _⟩)
  map_id c t := cov_mono K (K.top c) (fun _ g _ => ⟨t.A, C.id t.A, C.id t.A, (F.obj t.A).1.map g ((F.obj t.A).1.map (D.id c) t.x),
    F.map_id t.A _ _, ((F.obj t.A).1.obj _).trans (F.map_id t.A _ _) ((F.obj t.A).1.map_eqv g ((F.obj t.A).1.map_id c t.x)),
    (P.obj t.A).refl _⟩)
  map_comp f g t := cov_mono K (K.top _) (fun _ h _ => ⟨t.A, C.id t.A, C.id t.A,
    (F.obj t.A).1.map h ((F.obj t.A).1.map (D.comp f g) t.x), F.map_id t.A _ _,
    ((F.obj t.A).1.obj _).trans (F.map_id t.A _ _) ((F.obj t.A).1.map_eqv h ((F.obj t.A).1.map_comp f g t.x)),
    (P.obj t.A).refl _⟩)

theorem tensP_sep (hF : FlatF K F) : Separated K (TensP K F P hF) := fun _ _ hS a b h =>
  K.trans hS (fun _ f hf => cov_mono K (h _ f hf) (fun _ g ⟨E, u, v, z, h1, h2, h3⟩ =>
    ⟨E, u, v, z, ((F.obj a.A).1.obj _).trans h1 (((F.obj a.A).1.obj _).symm ((F.obj a.A).1.map_comp g f a.x)),
      ((F.obj b.A).1.obj _).trans h2 (((F.obj b.A).1.obj _).symm ((F.obj b.A).1.map_comp g f b.x)), h3⟩))

end Gt

end Found

#print axioms Found.Gt.locEq_trans
#print axioms Found.Gt.TensP
#print axioms Found.Gt.tensP_sep
#print axioms Found.Gt.fcmp
#print axioms Found.Gt.locEq_refl
#print axioms Found.Gt.locEq_symm
#print axioms Found.Gt.eqS_pull
