/-
  T194 (classifying topos), part 3. found/Gt3 — P⁺ is separated: two
  elements of P⁺(c) that agree after restriction along a covering sieve
  agree on the sieve of arrows where both families are defined and equal,
  which covers by transitivity.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt2

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (P : Psh.{0, 0, 0} C)

/-- the sieve where two elements of P⁺ agree -/
def agreeS {c : C.Ob} (a b : PElt J P c) : Sieve C c where
  S := fun h => ∃ (ha : a.S.S h) (hb : b.S.S h), (P.obj _).eqv (a.m.x h ha) (b.m.x h hb)
  resp := fun e ⟨ha, hb, q⟩ => ⟨a.S.resp e ha, b.S.resp e hb,
    (P.obj _).trans ((P.obj _).symm (a.m.resp ha (a.S.resp e ha) e)) ((P.obj _).trans q (b.m.resp hb (b.S.resp e hb) e))⟩
  stable := fun ⟨ha, hb, q⟩ g => ⟨a.S.stable ha g, b.S.stable hb g,
    (P.obj _).trans (a.m.compat _ ha g) ((P.obj _).trans (P.map_eqv g q) ((P.obj _).symm (b.m.compat _ hb g)))⟩

theorem plus_sep : Separated J (Plus J P) := fun c S hS a b hab => by
  refine ⟨agreeS J P a b, ?_, fun _ _ ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun _ _ ha hb ⟨ha', hb', q⟩ =>
    (P.obj _).trans (a.m.resp ha ha' (C.hrefl _)) ((P.obj _).trans q (b.m.resp hb' hb (C.hrefl _)))⟩
  have hT : J.cov (meetS S (meetS a.S b.S)) := cov_meet J hS (cov_meet J a.cov b.cov)
  refine J.trans hT (fun d f ⟨hfS, _, _⟩ => ?_)
  match hab d f hfS with
  | ⟨R, hR, inc, e⟩ =>
    exact cov_mono J hR (fun e' g hg => ⟨(inc e' g hg).1, (inc e' g hg).2, e e' g (inc e' g hg).1 (inc e' g hg).2 hg⟩)

end Gt

end Found

#print axioms Found.Gt.plus_sep
