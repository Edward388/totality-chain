/-
  T194 (classifying topos), part 74. found/Gt74 — the direct image of a
  functor F : C → Sh(D, K): for a sheaf Q, the presheaf on C
  A ↦ Hom(F(A), Q), restricted by precomposition with F(u).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt73

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K))

/-- the presheaf A ↦ Hom(F A, Q) -/
def DirP (Q : (ShCat K).Ob) : Psh.{0, 0, 0} C where
  obj A := ⟨PNat (F.obj A).1 Q.1, fun α β => ∀ c x, (Q.1.obj c).eqv (α.app c x) (β.app c x),
    fun _ _ _ => (Q.1.obj _).refl _, fun h c x => (Q.1.obj c).symm (h c x),
    fun h k c x => (Q.1.obj c).trans (h c x) (k c x)⟩
  map u α := compN (F.map u) α
  map_eqv _ _ _ h c _ := h c _
  map_resp α h c x := α.app_eqv c (F.map_resp h c x)
  map_id A α c x := α.app_eqv c (F.map_id A c x)
  map_comp u v α c x := α.app_eqv c (F.map_comp u v c x)

section Sh

variable (hF : FlatF K F) (Q : (ShCat K).Ob) {A : C.Ob} {S : Sieve C A} (m : MFam (DirP K F Q) S)

/-- one side of the well-definedness chain -/
theorem dir_side {d d1 d2 : D.Ob} {B E E' : C.Ob} (u : C.Hom B A) (hu : S.S u) (a : C.Hom E B) (w : C.Hom E' E)
    (g1 : D.Hom d1 d) (g2 : D.Hom d2 d1) (y : ((F.obj B).1.obj d).car) (z : ((F.obj E).1.obj d1).car)
    (z' : ((F.obj E').1.obj d2).car)
    (ha : ((F.obj B).1.obj d1).eqv ((F.map a).app d1 z) ((F.obj B).1.map g1 y))
    (hz' : ((F.obj E).1.obj d2).eqv ((F.map w).app d2 z') ((F.obj E).1.map g2 z)) :
    (Q.1.obj d2).eqv (Q.1.map g2 (Q.1.map g1 ((m.x u hu).app d y)))
      ((m.x (C.comp w (C.comp a u)) (S.resp (C.assoc w a u) (S.stable hu (C.comp w a)))).app d2 z') := by
  let PQ := Q.1
  let α := m.x u hu
  let PB := (F.obj B).1
  have i1 : (PQ.obj d1).eqv (PQ.map g1 (α.app d y)) (α.app d1 (PB.map g1 y)) := (PQ.obj d1).symm (α.nat g1 y)
  have i2 : (PQ.obj d1).eqv (α.app d1 (PB.map g1 y)) (α.app d1 ((F.map a).app d1 z)) := α.app_eqv d1 ((PB.obj d1).symm ha)
  have i3 : (PQ.obj d2).eqv (PQ.map g2 (α.app d1 ((F.map a).app d1 z))) (α.app d2 (PB.map g2 ((F.map a).app d1 z))) :=
    (PQ.obj d2).symm (α.nat g2 _)
  have i4 : (PB.obj d2).eqv (PB.map g2 ((F.map a).app d1 z)) ((F.map a).app d2 ((F.map w).app d2 z')) :=
    (PB.obj d2).trans ((PB.obj d2).symm ((F.map a).nat g2 z)) ((F.map a).app_eqv d2 (((F.obj E).1.obj d2).symm hz'))
  have i5 : (PB.obj d2).eqv ((F.map a).app d2 ((F.map w).app d2 z')) ((F.map (C.comp w a)).app d2 z') :=
    (PB.obj d2).symm (F.map_comp w a d2 z')
  have s1 : (PQ.obj d2).eqv (PQ.map g2 (PQ.map g1 (α.app d y))) (α.app d2 ((F.map (C.comp w a)).app d2 z')) :=
    (PQ.obj d2).trans (PQ.map_eqv g2 ((PQ.obj d1).trans i1 i2)) ((PQ.obj d2).trans i3
      (α.app_eqv d2 ((PB.obj d2).trans i4 i5)))
  exact (PQ.obj d2).trans s1 ((PQ.obj d2).trans ((PQ.obj d2).symm (m.compat u hu (C.comp w a) d2 z'))
    (m.resp _ _ (C.assoc w a u) d2 z'))

include hF in
/-- the matching family gives the same value on two lifts of the same element -/
theorem dir_wd {d : D.Ob} {B B' : C.Ob} (u : C.Hom B A) (hu : S.S u) (u' : C.Hom B' A) (hu' : S.S u')
    (y : ((F.obj B).1.obj d).car) (y' : ((F.obj B').1.obj d).car)
    (h : ((F.obj A).1.obj d).eqv ((F.map u).app d y) ((F.map u').app d y')) :
    (Q.1.obj d).eqv ((m.x u hu).app d y) ((m.x u' hu').app d y') := by
  let PQ := Q.1
  let PA := (F.obj A).1
  refine sheaf_sep K PQ Q.2 d _ (hF.pair y y') _ _ (fun d1 g1 ⟨E, a, b, z, ha, hb⟩ => ?_)
  have hz : (PA.obj d1).eqv ((F.map (C.comp a u)).app d1 z) ((F.map (C.comp b u')).app d1 z) :=
    (PA.obj d1).trans (F.map_comp a u d1 z) ((PA.obj d1).trans ((F.map u).app_eqv d1 ha) ((PA.obj d1).trans
      ((F.map u).nat g1 y) ((PA.obj d1).trans (PA.map_eqv g1 h) ((PA.obj d1).trans ((PA.obj d1).symm ((F.map u').nat g1 y'))
        ((PA.obj d1).trans ((F.map u').app_eqv d1 (((F.obj B').1.obj d1).symm hb)) ((PA.obj d1).symm (F.map_comp b u' d1 z)))))))
  refine sheaf_sep K PQ Q.2 d1 _ (hF.eqz _ _ z hz) _ _ (fun d2 g2 ⟨E', w, z', hw, hz'⟩ => ?_)
  exact (PQ.obj d2).trans (dir_side K F Q m u hu a w g1 g2 y z z' ha hz') ((PQ.obj d2).trans
    (m.resp _ _ hw d2 z') ((PQ.obj d2).symm (dir_side K F Q m u' hu' b w g1 g2 y' z z' hb hz')))

variable (J : GTop C) (Kc : CP.Classical') (hC : ContF J K F) (hS : J.cov S)

/-- the lifts of x along the sieve, at stage g -/
def LiftP {c d : D.Ob} (x : ((F.obj A).1.obj c).car) (g : D.Hom d c)
    (w : Σ' (B : C.Ob) (u : C.Hom B A) (_ : S.S u), ((F.obj B).1.obj d).car) : Prop :=
  ((F.obj A).1.obj d).eqv ((F.map w.2.1).app d w.2.2.2) ((F.obj A).1.map g x)

theorem lift_ex {c d : D.Ob} (x : ((F.obj A).1.obj c).car) {g : D.Hom d c} (hg : (HitS K F S x).S g) :
    ∃ w, LiftP K F (S := S) x g w :=
  match hg with
  | ⟨B, u, hu, y, h⟩ => ⟨⟨B, u, hu, y⟩, h⟩

/-- the local value of the glued map -/
def valL {c d : D.Ob} (x : ((F.obj A).1.obj c).car) {g : D.Hom d c} (hg : (HitS K F S x).S g) : (Q.1.obj d).car :=
  let w := Kc.ch (LiftP K F (S := S) x g) (lift_ex K F x hg)
  (m.x w.2.1 w.2.2.1).app d w.2.2.2

include hF in
theorem valL_spec {c d : D.Ob} (x : ((F.obj A).1.obj c).car) {g : D.Hom d c} (hg : (HitS K F S x).S g)
    {B : C.Ob} (u : C.Hom B A) (hu : S.S u) (y : ((F.obj B).1.obj d).car)
    (h : ((F.obj A).1.obj d).eqv ((F.map u).app d y) ((F.obj A).1.map g x)) :
    (Q.1.obj d).eqv (valL K F Q m Kc x hg) ((m.x u hu).app d y) :=
  have hw := Kc.ch_spec (LiftP K F (S := S) x g) (lift_ex K F x hg)
  dir_wd K F hF Q m _ _ u hu _ y (((F.obj A).1.obj d).trans hw (((F.obj A).1.obj d).symm h))

end Sh


end Gt

end Found

#print axioms Found.Gt.DirP
#print axioms Found.Gt.dir_wd
#print axioms Found.Gt.valL_spec
#print axioms Found.Gt.dir_side
#print axioms Found.Gt.lift_ex
