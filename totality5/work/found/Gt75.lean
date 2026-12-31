/-
  T194 (classifying topos), part 75. found/Gt75 — for a flat continuous F,
  the direct image A ↦ Hom(F(A), Q) is a J-sheaf: a matching family of maps
  on a covering sieve glues to the map sending x ∈ F(A) to the glued local
  values on its lifts (continuity gives lifts locally, flatness makes the
  values agree).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt74

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Q : (ShCat K).Ob) (J : GTop C) (Kc : CP.Classical') (hC : ContF J K F)

section G

variable {A : C.Ob} {S : Sieve C A} (m : MFam (DirP K F Q) S)

/-- the local values form a matching family -/
def valM {c : D.Ob} (x : ((F.obj A).1.obj c).car) : MFam Q.1 (HitS K F S x) where
  x _ hg := valL K F Q m Kc x hg
  resp {_} {_ g'} hg hg' e :=
    let w' := Kc.ch (LiftP K F (S := S) x g') (lift_ex K F x hg')
    have hw' := Kc.ch_spec (LiftP K F (S := S) x g') (lift_ex K F x hg')
    valL_spec K F hF Q m Kc x hg w'.2.1 w'.2.2.1 w'.2.2.2
      (((F.obj A).1.obj _).trans hw' ((F.obj A).1.map_resp x ((D.hsymm e))))
  compat {_ _} g hg k :=
    let w := Kc.ch (LiftP K F (S := S) x g) (lift_ex K F x hg)
    have hw := Kc.ch_spec (LiftP K F (S := S) x g) (lift_ex K F x hg)
    (Q.1.obj _).trans (valL_spec K F hF Q m Kc x (HitS K F S x |>.stable hg k) w.2.1 w.2.2.1
      ((F.obj w.1).1.map k w.2.2.2) (((F.obj A).1.obj _).trans ((F.map w.2.1).nat k w.2.2.2)
        (((F.obj A).1.obj _).trans ((F.obj A).1.map_eqv k hw) (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp k g x)))))
      ((m.x w.2.1 w.2.2.1).nat k w.2.2.2)

variable (hS : J.cov S)

def gluedApp {c : D.Ob} (x : ((F.obj A).1.obj c).car) : (Q.1.obj c).car :=
  Kc.ch (Amalg Q.1 (valM K F hF Q Kc m x)) (Q.2 c _ (hC A S hS c x) (valM K F hF Q Kc m x)).1

theorem glued_spec {c : D.Ob} (x : ((F.obj A).1.obj c).car) :
    Amalg Q.1 (valM K F hF Q Kc m x) (gluedApp K F hF Q J Kc hC m hS x) :=
  Kc.ch_spec (Amalg Q.1 (valM K F hF Q Kc m x)) (Q.2 c _ (hC A S hS c x) (valM K F hF Q Kc m x)).1

/-- the glued value on any lift -/
theorem glued_lift {c d : D.Ob} (x : ((F.obj A).1.obj c).car) (g : D.Hom d c) {B : C.Ob} (u : C.Hom B A)
    (hu : S.S u) (y : ((F.obj B).1.obj d).car) (h : ((F.obj A).1.obj d).eqv ((F.map u).app d y) ((F.obj A).1.map g x)) :
    (Q.1.obj d).eqv (Q.1.map g (gluedApp K F hF Q J Kc hC m hS x)) ((m.x u hu).app d y) :=
  (Q.1.obj d).trans (glued_spec K F hF Q J Kc hC m hS x d g ⟨B, u, hu, y, h⟩)
    (valL_spec K F hF Q m Kc x ⟨B, u, hu, y, h⟩ u hu y h)

def gluedN : PNat (F.obj A).1 Q.1 where
  app _ x := gluedApp K F hF Q J Kc hC m hS x
  app_eqv c {x x'} h := sheaf_sep K Q.1 Q.2 c _ (hC A S hS c x) _ _ (fun _ g ⟨_, u, hu, y, hy⟩ =>
    (Q.1.obj _).trans (glued_lift K F hF Q J Kc hC m hS x g u hu y hy) ((Q.1.obj _).symm
      (glued_lift K F hF Q J Kc hC m hS x' g u hu y (((F.obj A).1.obj _).trans hy ((F.obj A).1.map_eqv g h)))))
  nat f x := sheaf_sep K Q.1 Q.2 _ _ (hC A S hS _ ((F.obj A).1.map f x)) _ _ (fun _ g ⟨_, u, hu, y, hy⟩ =>
    (Q.1.obj _).trans (glued_lift K F hF Q J Kc hC m hS _ g u hu y hy) ((Q.1.obj _).symm ((Q.1.obj _).trans
      ((Q.1.obj _).symm (Q.1.map_comp g f _))
      (glued_lift K F hF Q J Kc hC m hS x (D.comp g f) u hu y (((F.obj A).1.obj _).trans hy
        (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp g f x)))))))

end G

include hF Kc hC in
theorem dirP_sheaf : IsSheaf J (DirP K F Q) := by
  intro A S hS m
  refine ⟨⟨gluedN K F hF Q J Kc hC m hS, fun B u hu c y => ?_⟩, fun a b ha hb c x => ?_⟩
  · exact sheaf_sep K Q.1 Q.2 c _ (hC A S hS c ((F.map u).app c y)) _ _ (fun _ g ⟨B', u', hu', y', hy'⟩ =>
      (Q.1.obj _).trans (glued_lift K F hF Q J Kc hC m hS _ g u' hu' y' hy') ((Q.1.obj _).trans
        (dir_wd K F hF Q m u' hu' u hu y' ((F.obj B).1.map g y) (((F.obj A).1.obj _).trans hy'
          (((F.obj A).1.obj _).symm ((F.map u).nat g y))))
        ((m.x u hu).nat g y)))
  · exact sheaf_sep K Q.1 Q.2 c _ (hC A S hS c x) _ _ (fun _ g ⟨B, u, hu, y, hy⟩ =>
      (Q.1.obj _).trans ((Q.1.obj _).symm (a.nat g x)) ((Q.1.obj _).trans (a.app_eqv _ (((F.obj A).1.obj _).symm hy))
        ((Q.1.obj _).trans (ha B u hu _ y) ((Q.1.obj _).trans ((Q.1.obj _).symm (hb B u hu _ y))
          ((Q.1.obj _).trans (b.app_eqv _ hy) (b.nat g x))))))


end Gt

end Found

#print axioms Found.Gt.valM
#print axioms Found.Gt.gluedN
#print axioms Found.Gt.dirP_sheaf
#print axioms Found.Gt.glued_spec
#print axioms Found.Gt.glued_lift
