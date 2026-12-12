/-
  T194 (classifying topos), part 82. found/Gt82 — toward equalizer
  preservation by the inverse image of a flat F: the unit P ⊗ F → (P ⊗ F)⁺
  reflects equivalence; if f*(α)(x) ≈ f*(β)(x), then locally the triples of
  x lift to triples of Eq(α, β) ⊗ F (equalize the two arrows of a local
  witness).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt81

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical')

theorem eta_inj (P : Psh.{0, 0, 0} C) {c : D.Ob} {s s' : Tri K F P c}
    (h : PEq K (TensP K F P hF) (etaE K (TensP K F P hF) s) (etaE K (TensP K F P hF) s')) : LocEq K F P s s' :=
  match h with
  | ⟨R, hR, _, e⟩ => tensP_sep K F P hF c R hR s s' (fun d f hf => e d f trivial trivial hf)

section Q

variable {P Q : Psh.{0, 0, 0} C} (α β : PNat P Q)

def evTri {c : D.Ob} (s : Tri K F (eqP α β) c) : Tri K F P c := ⟨s.A, evE s.p, s.x⟩

/-- stages where the triple of x lifts to the equalizer -/
def EqzR {c : D.Ob} (x : PElt K (TensP K F P hF) c) : Sieve D c where
  S := fun {d} g => ∃ (hx : x.S.S g) (s : Tri K F (eqP α β) d), LocEq K F P (evTri K F α β s) (x.m.x g hx)
  resp := fun e ⟨hx, s, h⟩ => ⟨x.S.resp e hx, s, locEq_trans K F P hF h (x.m.resp hx _ e)⟩
  stable := fun {_ _} {g} ⟨hx, s, h⟩ k => ⟨x.S.stable hx k, (TensP K F (eqP α β) hF).map k s,
    locEq_trans K F P hF ((TensP K F P hF).map_eqv k h) (locEq_symm K F P (x.m.compat g hx k))⟩

end Q

theorem eqzR_cov (P Q : (ShCat J).Ob) (α β : (ShCat J).Hom P Q) {c : D.Ob} (x : PElt K (TensP K F P.1 hF) c)
    (h : PEq K (TensP K F Q.1 hF) ((invMap J K F hF Kc α).app c x) ((invMap J K F hF Kc β).app c x)) :
    K.cov (EqzR K F hF α β x) := by
  let hQ := plus_sheaf K (TensP K F Q.1 hF) Kc (tensP_sep K F Q.1 hF)
  refine K.trans x.cov (fun d f hf => ?_)
  let t := x.m.x f hf
  have hα := extA_spec K (TensP K F P.1 hF) (Plus K (TensP K F Q.1 hF)) hQ
    (compN (tensMap K F hF α) (eta K (TensP K F Q.1 hF))) Kc x d f hf
  have hβ := extA_spec K (TensP K F P.1 hF) (Plus K (TensP K F Q.1 hF)) hQ
    (compN (tensMap K F hF β) (eta K (TensP K F Q.1 hF))) Kc x d f hf
  have le := eta_inj K F hF Q.1 (peq_trans K _ (peq_symm K _ hα) (peq_trans K _ (plus_map_eqv K _ f h) hβ))
  refine K.trans le (fun e g ⟨E, u, v, z, h1, h2, h3⟩ => ?_)
  refine cov_mono K (hF.eqz u v z (((F.obj t.A).1.obj e).trans h1 (((F.obj t.A).1.obj e).symm h2)))
    (fun e' g' ⟨E', w, z', hw, hz'⟩ => ?_)
  have hp : (Q.1.obj E').eqv (α.app E' (P.1.map (C.comp w u) t.p)) (β.app E' (P.1.map (C.comp w u) t.p)) :=
    (Q.1.obj E').trans (α.nat _ t.p) ((Q.1.obj E').trans (Q.1.map_comp w u _) ((Q.1.obj E').trans
      (Q.1.map_eqv w h3) ((Q.1.obj E').trans ((Q.1.obj E').symm (Q.1.map_comp w v _)) ((Q.1.obj E').trans
        (Q.1.map_resp _ (C.hsymm hw)) ((Q.1.obj E').symm (β.nat _ t.p))))))
  let sE : Tri K F (eqP α β) e' := ⟨E', mkE (P.1.map (C.comp w u) t.p) hp, z'⟩
  have hx : x.S.S (D.comp (D.comp g' g) f) := x.S.stable hf (D.comp g' g)
  refine ⟨hx, sE, ?_⟩
  exact locEq_trans K F P.1 hF (tri_lift K F P.1 t (D.comp g' g) (C.comp w u) z' (fcmp K F u w g g' h1 hz'))
    (locEq_symm K F P.1 (x.m.compat f hf (D.comp g' g)))

end Gt

end Found

#print axioms Found.Gt.eta_inj
#print axioms Found.Gt.EqzR
#print axioms Found.Gt.eqzR_cov
