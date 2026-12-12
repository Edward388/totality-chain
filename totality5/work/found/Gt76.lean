/-
  T194 (classifying topos), part 76. found/Gt76 — the direct image functor
  f_* : Sh(D, K) → Sh(C, J) of a flat continuous F; the tensor P ⊗ F is
  functorial in P; a map α : P → f_*(Q) gives a map P ⊗ F → Q,
  (A, p, x) ↦ α(p)(x).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt75

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (hC : ContF J K F)

/-- the direct image functor -/
def DirF : EFun (ShCat K) (ShCat J) where
  obj Q := ⟨DirP K F Q, dirP_sheaf K F hF Q J Kc hC⟩
  map {_ Q'} β := ⟨fun _ α => compN α β, fun _ {_ _} h c x => β.app_eqv c (h c x), fun _ _ _ _ => (Q'.1.obj _).refl _⟩
  map_resp h _ α c x := h c (α.app c x)
  map_id Q _ _ _ _ := (Q.1.obj _).refl _
  map_comp {_ _ Q''} _ _ _ _ _ _ := (Q''.1.obj _).refl _

section T

variable {P P' : Psh.{0, 0, 0} C}

/-- the tensor is functorial in P -/
def tensMap (π : PNat P P') : PNat (TensP K F P hF) (TensP K F P' hF) where
  app _ t := ⟨t.A, π.app t.A t.p, t.x⟩
  app_eqv _ {_ _} h := cov_mono K h (fun _ _ ⟨E, u, v, z, h1, h2, h3⟩ => ⟨E, u, v, z, h1, h2,
    (P'.obj E).trans ((P'.obj E).symm (π.nat u _)) ((P'.obj E).trans (π.app_eqv E h3) (π.nat v _))⟩)
  nat _ t := locEq_refl K F P' ⟨t.A, π.app t.A t.p, (F.obj t.A).1.map _ t.x⟩

variable (Q : (ShCat K).Ob)

/-- a map into the direct image gives a map out of the tensor -/
def tensTo (α : PNat P (DirP K F Q)) : PNat (TensP K F P hF) Q.1 where
  app _ t := (α.app t.A t.p).app _ t.x
  app_eqv c {t t'} h := sheaf_sep K Q.1 Q.2 c _ h _ _ (fun d g ⟨E, u, v, z, h1, h2, h3⟩ =>
    (Q.1.obj d).trans ((Q.1.obj d).symm ((α.app t.A t.p).nat g t.x)) ((Q.1.obj d).trans
      ((α.app t.A t.p).app_eqv d (((F.obj t.A).1.obj d).symm h1)) ((Q.1.obj d).trans
        ((Q.1.obj d).symm (α.nat u t.p d z)) ((Q.1.obj d).trans (α.app_eqv E h3 d z) ((Q.1.obj d).trans
          (α.nat v t'.p d z) ((Q.1.obj d).trans ((α.app t'.A t'.p).app_eqv d h2) ((α.app t'.A t'.p).nat g t'.x)))))))
  nat f t := (α.app t.A t.p).nat f t.x

end T

end Gt

end Found

#print axioms Found.Gt.DirF
#print axioms Found.Gt.tensMap
#print axioms Found.Gt.tensTo
