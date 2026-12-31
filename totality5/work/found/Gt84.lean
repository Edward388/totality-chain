/-
  T194 (classifying topos), part 84. found/Gt84 — Diaconescu round trip on
  functors: for a flat continuous F on a subcanonical site, the functor of
  its geometric morphism, A ↦ f*(y A) = (y A ⊗ F)⁺, is isomorphic to F:
  x ↦ [A, id, x] with inverse [B, u, y] ↦ F(u)(y), natural in A.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt83

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (A : C.Ob)

/-- evaluation y A ⊗ F → F(A) -/
def evT : PNat (TensP K F (yo C A) hF) (F.obj A).1 where
  app _ t := (F.map t.p).app _ t.x
  app_eqv c {t t'} h := sheaf_sep K (F.obj A).1 (F.obj A).2 c _ h _ _ (fun d g ⟨_, u, v, z, h1, h2, h3⟩ =>
    ((F.obj A).1.obj d).trans (((F.obj A).1.obj d).symm ((F.map t.p).nat g t.x)) (((F.obj A).1.obj d).trans
      ((F.map t.p).app_eqv d (((F.obj t.A).1.obj d).symm h1)) (((F.obj A).1.obj d).trans
        (((F.obj A).1.obj d).symm (F.map_comp u t.p d z)) (((F.obj A).1.obj d).trans (F.map_resp h3 d z)
          (((F.obj A).1.obj d).trans (F.map_comp v t'.p d z) (((F.obj A).1.obj d).trans
            ((F.map t'.p).app_eqv d h2) ((F.map t'.p).nat g t'.x)))))))
  nat _ t := (F.map t.p).nat _ t.x

/-- the unit F(A) → (y A ⊗ F)⁺ -/
def toT : PNat (F.obj A).1 (Plus K (TensP K F (yo C A) hF)) where
  app _ x := etaE K (TensP K F (yo C A) hF) ⟨A, C.id A, x⟩
  app_eqv c {x _} h := (eta K (TensP K F (yo C A) hF)).app_eqv c (cov_mono K (K.top c) (fun _ g _ =>
    ⟨A, C.id A, C.id A, (F.obj A).1.map g x, F.map_id A _ _, ((F.obj A).1.obj _).trans (F.map_id A _ _)
      ((F.obj A).1.map_eqv g h), C.hrefl _⟩))
  nat f x := (eta K (TensP K F (yo C A) hF)).nat f ⟨A, C.id A, x⟩

def fromT : PNat (Plus K (TensP K F (yo C A) hF)) (F.obj A).1 :=
  extN K (TensP K F (yo C A) hF) (F.obj A).1 (F.obj A).2 (evT K F hF A) Kc

theorem from_to {c : D.Ob} (x : ((F.obj A).1.obj c).car) :
    ((F.obj A).1.obj c).eqv ((fromT K F hF Kc A).app c ((toT K F hF A).app c x)) x :=
  ((F.obj A).1.obj c).trans (ext_unit K (TensP K F (yo C A) hF) (F.obj A).1 (F.obj A).2 (evT K F hF A) Kc c _)
    (F.map_id A c x)

theorem tri_id_lift {c : D.Ob} (t : Tri K F (yo C A) c) :
    LocEq K F (yo C A) ⟨A, C.id A, (F.map t.p).app c t.x⟩ t :=
  cov_mono K (K.top c) (fun _ g _ => ⟨t.A, t.p, C.id t.A, (F.obj t.A).1.map g t.x, (F.map t.p).nat g t.x,
    F.map_id t.A _ _, C.htrans (C.comp_id t.p) (C.hsymm (C.id_comp t.p))⟩)

theorem to_from {c : D.Ob} (a : PElt K (TensP K F (yo C A) hF) c) :
    PEq K (TensP K F (yo C A) hF) ((toT K F hF A).app c ((fromT K F hF Kc A).app c a)) a :=
  ext_uniq K (TensP K F (yo C A) hF) (Plus K (TensP K F (yo C A) hF))
    (plus_sheaf K (TensP K F (yo C A) hF) Kc (tensP_sep K F (yo C A) hF))
    (compN (fromT K F hF Kc A) (toT K F hF A)) (idN _) (fun c t => peq_trans K _
      ((toT K F hF A).app_eqv c (ext_unit K (TensP K F (yo C A) hF) (F.obj A).1 (F.obj A).2 (evT K F hF A) Kc c t))
      ((eta K (TensP K F (yo C A) hF)).app_eqv c (tri_id_lift K F A t))) c a

/-- naturality of the unit in A -/
theorem to_nat {A' : C.Ob} (v : C.Hom A A') {c : D.Ob} (x : ((F.obj A).1.obj c).car) :
    LocEq K F (yo C A') ⟨A', C.id A', (F.map v).app c x⟩ ⟨A, C.comp (C.id A) v, x⟩ :=
  cov_mono K (K.top c) (fun _ g _ => ⟨A, v, C.id A, (F.obj A).1.map g x, (F.map v).nat g x, F.map_id A _ _,
    C.htrans (C.comp_id v) (C.hsymm (C.htrans (C.id_comp _) (C.id_comp v)))⟩)

end Gt

end Found

#print axioms Found.Gt.evT
#print axioms Found.Gt.from_to
#print axioms Found.Gt.to_from
#print axioms Found.Gt.to_nat
#print axioms Found.Gt.tri_id_lift
