/-
  T194 (classifying topos), part 70. found/Gt70 — in the sheaf category
  Sh(D, K), a jointly epimorphic family of maps into Q is jointly locally
  surjective: compare the characteristic map of the locally-hit elements
  with "true", as maps Q → Ω_K.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt69

namespace Found

namespace Gt

open Sh

variable {D : ECat.{0, 0}} (K : GTop D)

section F

variable {I : Type} {P : I → (ShCat K).Ob} {Q : (ShCat K).Ob} (α : (i : I) → (ShCat K).Hom (P i) Q)

/-- the stages where q is hit by the family -/
def HitQ {c : D.Ob} (q : (Q.1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (i : I) (y : ((P i).1.obj d).car), (Q.1.obj d).eqv ((α i).app d y) (Q.1.map g q)
  resp := fun e ⟨i, y, h⟩ => ⟨i, y, (Q.1.obj _).trans h (Q.1.map_resp q e)⟩
  stable := fun {_ _} {g} ⟨i, y, h⟩ k => ⟨i, (P i).1.map k y, (Q.1.obj _).trans ((α i).nat k y)
    ((Q.1.obj _).trans (Q.1.map_eqv k h) ((Q.1.obj _).symm (Q.1.map_comp k g q)))⟩

def JEpi : Prop :=
  ∀ (R : (ShCat K).Ob) (β γ : (ShCat K).Hom Q R),
    (∀ i, (ShCat K).heq ((ShCat K).comp (α i) β) ((ShCat K).comp (α i) γ)) → (ShCat K).heq β γ

theorem hitQ_move {c d : D.Ob} {q q' : (Q.1.obj c).car} (h : (Q.1.obj c).eqv q q') {g g' : D.Hom d c}
    (e : D.heq g g') : SEq (HitQ K α (Q.1.map g q)) (HitQ K α (Q.1.map g' q')) := fun _ k =>
  ⟨fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy (Q.1.map_eqv k ((Q.1.obj _).trans (Q.1.map_eqv g h) (Q.1.map_resp q' e)))⟩,
   fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy (Q.1.map_eqv k ((Q.1.obj _).symm
      ((Q.1.obj _).trans (Q.1.map_eqv g h) (Q.1.map_resp q' e))))⟩⟩

theorem hitQ_pull {c d e : D.Ob} (q : (Q.1.obj c).car) (g : D.Hom d c) (k : D.Hom e d) :
    SEq (pullS k (HitQ K α (Q.1.map g q))) (HitQ K α (Q.1.map (D.comp k g) q)) := fun _ j =>
  ⟨fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy ((Q.1.obj _).trans (Q.1.map_comp j k _)
      (Q.1.map_eqv j ((Q.1.obj _).symm (Q.1.map_comp k g q))))⟩,
   fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy ((Q.1.obj _).trans (Q.1.map_eqv j (Q.1.map_comp k g q))
      ((Q.1.obj _).symm (Q.1.map_comp j k _)))⟩⟩

theorem hitQ_eq {c : D.Ob} {q q' : (Q.1.obj c).car} (h : (Q.1.obj c).eqv q q') : SEq (HitQ K α q) (HitQ K α q') :=
  fun _ j => ⟨fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy (Q.1.map_eqv j h)⟩,
    fun ⟨i, y, hy⟩ => ⟨i, y, (Q.1.obj _).trans hy (Q.1.map_eqv j ((Q.1.obj _).symm h))⟩⟩

/-- the characteristic sieve of the locally-hit part -/
def ChiS {c : D.Ob} (q : (Q.1.obj c).car) : Sieve D c where
  S := fun {_} g => K.cov (HitQ K α (Q.1.map g q))
  resp := fun e h => K.resp (hitQ_move K α ((Q.1.obj _).refl q) e) h
  stable := fun {_ _} {g} h k => K.resp (hitQ_pull K α q g k) (K.pull k h)

theorem chiS_closed {c : D.Ob} (q : (Q.1.obj c).car) : ClosedS K (ChiS K α q) := fun _ h hc =>
  K.trans hc (fun _ k hk => K.resp (fun _ j => (hitQ_pull K α q h k _ j).symm) hk)

/-- the characteristic map Q → Ω_K -/
def chiN : PNat Q.1 (OmP K) where
  app _ q := ⟨ChiS K α q, chiS_closed K α q⟩
  app_eqv _ {_ _} h _ g := ⟨fun x => K.resp (hitQ_move K α h (D.hrefl g)) x,
    fun x => K.resp (hitQ_move K α ((Q.1.obj _).symm h) (D.hrefl g)) x⟩
  nat f q _ g := ⟨fun x => K.resp (hitQ_eq K α ((Q.1.obj _).symm (Q.1.map_comp g f q))) x,
    fun x => K.resp (hitQ_eq K α (Q.1.map_comp g f q)) x⟩

/-- the constant map "true" -/
def trueN : PNat Q.1 (OmP K) where
  app c _ := ⟨maxS c, fun _ _ _ => trivial⟩
  app_eqv _ {_ _} _ _ _ := Iff.rfl
  nat _ _ _ _ := Iff.rfl

theorem jepi_loc (h : JEpi K α) {c : D.Ob} (q : (Q.1.obj c).car) : K.cov (HitQ K α q) := by
  have e := h ⟨OmP K, omP_sheaf K⟩ (chiN K α) (trueN K) (fun i d y _ g => ⟨fun _ => trivial, fun _ =>
    cov_mono K (K.top _) (fun _ k _ => ⟨i, (P i).1.map (D.comp k g) y, (Q.1.obj _).trans ((α i).nat _ y)
      ((Q.1.map_comp k g _))⟩)⟩)
  have x := (e c q _ (D.id c)).2 trivial
  exact K.resp (hitQ_eq K α (Q.1.map_id c q)) x

end F

end Gt

end Found

#print axioms Found.Gt.chiN
#print axioms Found.Gt.jepi_loc
#print axioms Found.Gt.hitQ_move
#print axioms Found.Gt.hitQ_pull
#print axioms Found.Gt.hitQ_eq
#print axioms Found.Gt.chiS_closed
