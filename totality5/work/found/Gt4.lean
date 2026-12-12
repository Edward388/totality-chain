/-
  T194 (classifying topos), part 4. found/Gt4 — if P is separated then P⁺
  is a sheaf: a matching family of elements of P⁺ on a covering sieve is
  glued on the sieve of composites h ∘ f (h in the sieve of the element at
  f); the value at g is read off any such representation (chosen by the
  classical point), and different representations agree by separatedness.
  Hence P⁺⁺ is a sheaf for every presheaf P (sheafification).

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K, for choosing representations).
-/
import found.Gt3
import found.ClassicalPoint

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (P : Psh.{0, 0, 0} C)

section Glue

variable {c : C.Ob} {S : Sieve C c} (M : MFam (Plus J P) S)

structure Rep {e : C.Ob} (g : C.Hom e c) where
  d : C.Ob
  f : C.Hom d c
  hf : S.S f
  h : C.Hom e d
  eq : C.heq g (C.comp h f)
  mem : (M.x f hf).S.S h

def GS : Sieve C c where
  S := fun g => ∃ _ : Rep J P M g, True
  resp := fun e ⟨r, _⟩ => ⟨⟨r.d, r.f, r.hf, r.h, C.htrans (C.hsymm e) r.eq, r.mem⟩, trivial⟩
  stable := fun ⟨r, _⟩ k => ⟨⟨r.d, r.f, r.hf, C.comp k r.h,
    C.htrans (C.rcong k r.eq) (C.hsymm (C.assoc k r.h r.f)), (M.x r.f r.hf).S.stable r.mem k⟩, trivial⟩

def val {e : C.Ob} {g : C.Hom e c} (r : Rep J P M g) : (P.obj e).car := (M.x r.f r.hf).m.x r.h r.mem

variable (hsep : Separated J P)

include hsep in
/-- two representations of equivalent arrows give equal values -/
theorem wd {e : C.Ob} {g g' : C.Hom e c} (r : Rep J P M g) (r' : Rep J P M g') (eg : C.heq g g') :
    (P.obj e).eqv (val J P M r) (val J P M r') := by
  have e1 : PEq J P (M.x (C.comp r.h r.f) (S.stable r.hf r.h)) (resE J P r.h (M.x r.f r.hf)) :=
    M.compat r.f r.hf r.h
  have e2 : PEq J P (M.x (C.comp r'.h r'.f) (S.stable r'.hf r'.h)) (resE J P r'.h (M.x r'.f r'.hf)) :=
    M.compat r'.f r'.hf r'.h
  have e3 : PEq J P (M.x (C.comp r.h r.f) (S.stable r.hf r.h)) (M.x (C.comp r'.h r'.f) (S.stable r'.hf r'.h)) :=
    M.resp _ _ (C.htrans (C.hsymm r.eq) (C.htrans eg r'.eq))
  match peq_trans J P (peq_symm J P e1) (peq_trans J P e3 e2) with
  | ⟨R, hR, inc, ag⟩ =>
    refine hsep e (meetS R (meetS (pullS r.h (M.x r.f r.hf).S) (pullS r'.h (M.x r'.f r'.hf).S)))
      (cov_meet J hR (cov_meet J (J.pull r.h (M.x r.f r.hf).cov) (J.pull r'.h (M.x r'.f r'.hf).cov))) _ _
      (fun d k ⟨hk, h1, h2⟩ => ?_)
    exact (P.obj d).trans ((P.obj d).symm ((M.x r.f r.hf).m.compat r.h r.mem k))
      ((P.obj d).trans (ag d k h1 h2 hk) ((M.x r'.f r'.hf).m.compat r'.h r'.mem k))

variable (K : CP.Classical')

def rep {e : C.Ob} {g : C.Hom e c} (hg : (GS J P M).S g) : Rep J P M g :=
  K.ch (fun _ => True) (match hg with | ⟨r, _⟩ => ⟨r, trivial⟩)

def glueM : MFam P (GS J P M) where
  x := fun g hg => val J P M (rep J P M K hg)
  resp := fun hg hg' e => wd J P M hsep _ _ e
  compat := fun {_ _} g hg k => by
    let r := rep J P M K hg
    let r2 : Rep J P M (C.comp k g) := ⟨r.d, r.f, r.hf, C.comp k r.h,
      C.htrans (C.rcong k r.eq) (C.hsymm (C.assoc k r.h r.f)), (M.x r.f r.hf).S.stable r.mem k⟩
    exact (P.obj _).trans (wd J P M hsep _ r2 (C.hrefl _)) ((M.x r.f r.hf).m.compat r.h r.mem k)

include hsep K in
theorem glue_amalg (hS : J.cov S) :
    ∃ a : PElt J P c, ∀ d (f : C.Hom d c) (hf : S.S f), PEq J P (resE J P f a) (M.x f hf) := by
  have hT : J.cov (GS J P M) := J.trans hS (fun d f hf => cov_mono J (M.x f hf).cov
    (fun e h hh => ⟨⟨d, f, hf, h, C.hrefl _, hh⟩, trivial⟩))
  refine ⟨⟨GS J P M, hT, glueM J P M hsep K⟩, fun d f hf => ⟨(M.x f hf).S, (M.x f hf).cov,
    fun e h hh => ⟨⟨⟨d, f, hf, h, C.hrefl _, hh⟩, trivial⟩, hh⟩, fun e h h1 h2 _ => ?_⟩⟩
  exact wd J P M hsep _ ⟨d, f, hf, h, C.hrefl _, h2⟩ (C.hrefl _)

end Glue

theorem plus_sheaf (K : CP.Classical') (hsep : Separated J P) : IsSheaf J (Plus J P) := fun c S hS M =>
  ⟨match glue_amalg J P M hsep K hS with
    | ⟨a, ha⟩ => ⟨a, fun d f hf => ha d f hf⟩,
   fun a b ha hb => plus_sep J P c S hS a b (fun d f hf =>
     peq_trans J P (ha d f hf) (peq_symm J P (hb d f hf)))⟩

/-- sheafification: P⁺⁺ is a sheaf -/
theorem sheafify (K : CP.Classical') : IsSheaf J (Plus J (Plus J P)) :=
  plus_sheaf J (Plus J P) K (plus_sep J P)

end Gt

end Found

#print axioms Found.Gt.wd
#print axioms Found.Gt.glueM
#print axioms Found.Gt.glue_amalg
#print axioms Found.Gt.plus_sheaf
#print axioms Found.Gt.sheafify
