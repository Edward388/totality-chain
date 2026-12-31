/-
  T194 (classifying topos), part 80. found/Gt80 — the inverse image of a
  flat F preserves binary products: a pair of elements of (P ⊗ F)⁺ and
  (Q ⊗ F)⁺ gives an element of ((P × Q) ⊗ F)⁺ (locally, pair the two
  triples' F-parts), whose projections are the given elements.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt79

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical')

/-- a triple restricted along a lift is equivalent to the lifted triple -/
theorem tri_lift (P : Psh.{0, 0, 0} C) {c d : D.Ob} (t : Tri K F P c) (h : D.Hom d c) {E : C.Ob} (u : C.Hom E t.A)
    (z : ((F.obj E).1.obj d).car) (hz : ((F.obj t.A).1.obj d).eqv ((F.map u).app d z) ((F.obj t.A).1.map h t.x)) :
    LocEq K F P ⟨E, P.map u t.p, z⟩ ⟨t.A, t.p, (F.obj t.A).1.map h t.x⟩ :=
  cov_mono K (K.top d) (fun _ k _ => ⟨E, C.id E, u, (F.obj E).1.map k z, F.map_id E _ _,
    ((F.obj t.A).1.obj _).trans ((F.map u).nat k z) ((F.obj t.A).1.map_eqv k hz), P.map_id E _⟩)

/-- restricting an element of P⁺ along a member of its sieve gives the unit of its value -/
theorem res_eta {X : Psh.{0, 0, 0} D} {c d : D.Ob} (a : PElt K X c) (f : D.Hom d c) (hf : a.S.S f) :
    PEq K X (resE K X f a) (etaE K X (a.m.x f hf)) :=
  ⟨maxS d, K.top d, fun _ _ _ => ⟨a.S.stable hf _, trivial⟩, fun _ _ _ _ _ => a.m.compat f hf _⟩

section Pr

variable (P Q : Psh.{0, 0, 0} C)

def PrS {c : D.Ob} (a : PElt K (TensP K F P hF) c) (b : PElt K (TensP K F Q hF) c) : Sieve D c where
  S := fun {d} g => ∃ (ha : a.S.S g) (hb : b.S.S g) (w : Tri K F (prodP P Q) d),
    LocEq K F P (triFst K F P Q w) (a.m.x g ha) ∧ LocEq K F Q (triSnd K F P Q w) (b.m.x g hb)
  resp := fun e ⟨ha, hb, w, h1, h2⟩ => ⟨a.S.resp e ha, b.S.resp e hb, w,
    locEq_trans K F P hF h1 (a.m.resp ha (a.S.resp e ha) e), locEq_trans K F Q hF h2 (b.m.resp hb (b.S.resp e hb) e)⟩
  stable := fun {_ _} {g} ⟨ha, hb, w, h1, h2⟩ k => ⟨a.S.stable ha k, b.S.stable hb k, (TensP K F (prodP P Q) hF).map k w,
    locEq_trans K F P hF ((TensP K F P hF).map_eqv k h1) (locEq_symm K F P (a.m.compat g ha k)),
    locEq_trans K F Q hF ((TensP K F Q hF).map_eqv k h2) (locEq_symm K F Q (b.m.compat g hb k))⟩

theorem prS_cov {c : D.Ob} (a : PElt K (TensP K F P hF) c) (b : PElt K (TensP K F Q hF) c) :
    K.cov (PrS K F hF P Q a b) :=
  K.trans (cov_meet K a.cov b.cov) (fun _ g ⟨ha, hb⟩ => cov_mono K (hF.pair (a.m.x g ha).x (b.m.x g hb).x)
    (fun _ h ⟨E, u, v, z, hu, hv⟩ => ⟨a.S.stable ha h, b.S.stable hb h,
      ⟨E, (P.map u (a.m.x g ha).p, Q.map v (b.m.x g hb).p), z⟩,
      locEq_trans K F P hF (tri_lift K F P _ h u z hu) (locEq_symm K F P (a.m.compat g ha h)),
      locEq_trans K F Q hF (tri_lift K F Q _ h v z hv) (locEq_symm K F Q (b.m.compat g hb h))⟩))

section E

variable {c : D.Ob} (a : PElt K (TensP K F P hF) c) (b : PElt K (TensP K F Q hF) c)

theorem prS_a {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) : a.S.S g :=
  match hg with | ⟨ha, _, _, _, _⟩ => ha
theorem prS_b {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) : b.S.S g :=
  match hg with | ⟨_, hb, _, _, _⟩ => hb

def PrW {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) (w : Tri K F (prodP P Q) d) : Prop :=
  LocEq K F P (triFst K F P Q w) (a.m.x g (prS_a K F hF P Q a b hg)) ∧
  LocEq K F Q (triSnd K F P Q w) (b.m.x g (prS_b K F hF P Q a b hg))

theorem prW_ex {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) : ∃ w, PrW K F hF P Q a b hg w :=
  match hg with
  | ⟨ha, hb, w, h1, h2⟩ => ⟨w, locEq_trans K F P hF h1 (a.m.resp ha _ (D.hrefl g)),
      locEq_trans K F Q hF h2 (b.m.resp hb _ (D.hrefl g))⟩

def pickPr {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) : Tri K F (prodP P Q) d :=
  Kc.ch (PrW K F hF P Q a b hg) (prW_ex K F hF P Q a b hg)

theorem pickPr_spec {d : D.Ob} {g : D.Hom d c} (hg : (PrS K F hF P Q a b).S g) :
    PrW K F hF P Q a b hg (pickPr K F hF Kc P Q a b hg) :=
  Kc.ch_spec (PrW K F hF P Q a b hg) (prW_ex K F hF P Q a b hg)

def prElt : PElt K (TensP K F (prodP P Q) hF) c :=
  ⟨PrS K F hF P Q a b, prS_cov K F hF P Q a b,
   ⟨fun _ hg => pickPr K F hF Kc P Q a b hg,
    fun {_} {_ _} hg hg' e => locEq_pair K F hF P Q _ _
      (locEq_trans K F P hF (pickPr_spec K F hF Kc P Q a b hg).1 (locEq_trans K F P hF (a.m.resp _ _ e)
        (locEq_symm K F P (pickPr_spec K F hF Kc P Q a b hg').1)))
      (locEq_trans K F Q hF (pickPr_spec K F hF Kc P Q a b hg).2 (locEq_trans K F Q hF (b.m.resp _ _ e)
        (locEq_symm K F Q (pickPr_spec K F hF Kc P Q a b hg').2))),
    fun g hg k => locEq_pair K F hF P Q _ _
      (locEq_trans K F P hF (pickPr_spec K F hF Kc P Q a b _).1 (locEq_trans K F P hF (a.m.compat g _ k)
        ((TensP K F P hF).map_eqv k (locEq_symm K F P (pickPr_spec K F hF Kc P Q a b hg).1))))
      (locEq_trans K F Q hF (pickPr_spec K F hF Kc P Q a b _).2 (locEq_trans K F Q hF (b.m.compat g _ k)
        ((TensP K F Q hF).map_eqv k (locEq_symm K F Q (pickPr_spec K F hF Kc P Q a b hg).2))))⟩⟩

end E

end Pr

end Gt

end Found

#print axioms Found.Gt.tri_lift
#print axioms Found.Gt.res_eta
#print axioms Found.Gt.prS_cov
#print axioms Found.Gt.prElt
#print axioms Found.Gt.prS_a
#print axioms Found.Gt.prS_b
#print axioms Found.Gt.prW_ex
#print axioms Found.Gt.pickPr_spec
