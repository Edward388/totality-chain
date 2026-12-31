/-
  T194 (classifying topos), part 5. found/Gt5 — the universal property of
  the plus construction: a natural map α : P → F into a sheaf F extends to
  P⁺ → F (an element (S, m) goes to the amalgamation of α ∘ m, chosen by
  the classical point), the extension composed with the unit is α, and two
  extensions agreeing with α after the unit agree. Applied twice, maps
  from P into sheaves factor uniquely through the sheafification P⁺⁺.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Gt4

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (P F : Psh.{0, 0, 0} C) (hF : IsSheaf J F) (α : PNat P F) (K : CP.Classical')

/-- α applied to a matching family -/
def mapM {c : C.Ob} {S : Sieve C c} (m : MFam P S) : MFam F S where
  x := fun f hf => α.app _ (m.x f hf)
  resp := fun hf hf' e => α.app_eqv _ (m.resp hf hf' e)
  compat := fun f hf g => (F.obj _).trans (α.app_eqv _ (m.compat f hf g)) (α.nat g (m.x f hf))

include hF in
theorem ext_ex {c : C.Ob} (a : PElt J P c) : ∃ y, Amalg F (mapM P F α a.m) y :=
  (hF c a.S a.cov (mapM P F α a.m)).1

def extA {c : C.Ob} (a : PElt J P c) : (F.obj c).car := K.ch _ (ext_ex J P F hF α a)

theorem extA_spec {c : C.Ob} (a : PElt J P c) : Amalg F (mapM P F α a.m) (extA J P F hF α K a) :=
  K.ch_spec _ (ext_ex J P F hF α a)

include hF in
/-- an amalgamation is determined by agreement on a covering sieve -/
theorem amalg_eq {c : C.Ob} {y z : (F.obj c).car} (R : Sieve C c) (hR : J.cov R)
    (h : ∀ d (f : C.Hom d c), R.S f → (F.obj d).eqv (F.map f y) (F.map f z)) : (F.obj c).eqv y z :=
  sheaf_sep J F hF c R hR y z h

def extN : PNat (Plus J P) F where
  app _ a := extA J P F hF α K a
  app_eqv _ {a b} h := match h with
    | ⟨R, hR, inc, e⟩ => amalg_eq J F hF R hR (fun d f hf =>
        (F.obj d).trans (extA_spec J P F hF α K a d f (inc d f hf).1)
          ((F.obj d).trans (α.app_eqv d (e d f (inc d f hf).1 (inc d f hf).2 hf))
            ((F.obj d).symm (extA_spec J P F hF α K b d f (inc d f hf).2))))
  nat {_ _} g a := amalg_eq J F hF (pullS g a.S) (J.pull g a.cov) (fun d f hf =>
    (F.obj d).trans (extA_spec J P F hF α K (resE J P g a) d f hf)
      ((F.obj d).trans ((F.obj d).symm (extA_spec J P F hF α K a d (C.comp f g) hf))
        ((F.obj d).trans (F.map_comp f g _) ((F.obj d).refl _))))

theorem ext_unit (c : C.Ob) (x : (P.obj c).car) :
    (F.obj c).eqv (extA J P F hF α K (etaE J P x)) (α.app c x) :=
  amalg_eq J F hF (maxS c) (J.top c) (fun d f _ =>
    (F.obj d).trans (extA_spec J P F hF α K (etaE J P x) d f trivial) (α.nat f x))

include hF in
/-- uniqueness: maps P⁺ → F agreeing after the unit agree -/
theorem ext_uniq (β γ : PNat (Plus J P) F)
    (h : ∀ c x, (F.obj c).eqv (β.app c (etaE J P x)) (γ.app c (etaE J P x))) :
    ∀ c a, (F.obj c).eqv (β.app c a) (γ.app c a) := fun c a =>
  amalg_eq J F hF a.S a.cov (fun d f hf => by
    -- the restriction of a along f agrees with the unit of its value at f
    have e : PEq J P (resE J P f a) (etaE J P (a.m.x f hf)) :=
      ⟨maxS d, J.top d, fun _ _ _ => ⟨a.S.stable hf _, trivial⟩, fun _ g h1 _ _ => a.m.compat f hf g⟩
    exact (F.obj d).trans ((F.obj d).symm (β.nat f a)) ((F.obj d).trans (β.app_eqv d e)
      ((F.obj d).trans (h d _) ((F.obj d).trans ((F.obj d).symm (γ.app_eqv d e)) (γ.nat f a)))))

end Gt

end Found

#print axioms Found.Gt.extN
#print axioms Found.Gt.ext_unit
#print axioms Found.Gt.ext_uniq
#print axioms Found.Gt.ext_ex
#print axioms Found.Gt.extA_spec
#print axioms Found.Gt.amalg_eq
