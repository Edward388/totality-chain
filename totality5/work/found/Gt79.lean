/-
  T194 (classifying topos), part 79. found/Gt79 — for a flat F, two triples
  of (P × Q) ⊗ F are locally equivalent as soon as their P-components and
  their Q-components are (combine the two local witnesses by pairing and
  equalize the arrows twice).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt78

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (P Q : Psh.{0, 0, 0} C)

def triFst {c : D.Ob} (t : Tri K F (prodP P Q) c) : Tri K F P c := ⟨t.A, t.p.1, t.x⟩
def triSnd {c : D.Ob} (t : Tri K F (prodP P Q) c) : Tri K F Q c := ⟨t.A, t.p.2, t.x⟩

theorem assoc3 {X0 X1 X2 X3 X4 : C.Ob} (k2 : C.Hom X0 X1) (k : C.Hom X1 X2) (a : C.Hom X2 X3) (u : C.Hom X3 X4) :
    C.heq (C.comp k2 (C.comp k (C.comp a u))) (C.comp (C.comp k2 (C.comp k a)) u) :=
  C.htrans (C.comp_resp (C.hrefl k2) (C.hsymm (C.assoc k a u))) (C.hsymm (C.assoc k2 (C.comp k a) u))

include hF in
theorem locEq_pair {c : D.Ob} (t t' : Tri K F (prodP P Q) c) (h1 : LocEq K F P (triFst K F P Q t) (triFst K F P Q t'))
    (h2 : LocEq K F Q (triSnd K F P Q t) (triSnd K F P Q t')) : LocEq K F (prodP P Q) t t' := by
  refine K.trans (cov_meet K h1 h2) (fun d g1 ⟨⟨E1, u1, v1, z1, a1, b1, c1⟩, ⟨E2, u2, v2, z2, a2, b2, c2⟩⟩ => ?_)
  refine K.trans (hF.pair z1 z2) (fun d2 g2 ⟨E3, a, b, z3, ha, hb⟩ => ?_)
  let FA := (F.obj t.A).1
  let FA' := (F.obj t'.A).1
  have m1 : (FA.obj d2).eqv ((F.map (C.comp a u1)).app d2 z3) ((F.map (C.comp b u2)).app d2 z3) :=
    (FA.obj d2).trans (fcmp K F u1 a g1 g2 a1 ha) ((FA.obj d2).symm (fcmp K F u2 b g1 g2 a2 hb))
  refine K.trans (hF.eqz _ _ z3 m1) (fun d3 g3 ⟨E4, k, z4, hk, hz4⟩ => ?_)
  have m2 : (FA'.obj d3).eqv ((F.map (C.comp k (C.comp a v1))).app d3 z4) ((F.map (C.comp k (C.comp b v2))).app d3 z4) :=
    (FA'.obj d3).trans (fcmp K F (C.comp a v1) k (D.comp g2 g1) g3 (fcmp K F v1 a g1 g2 b1 ha) hz4)
      ((FA'.obj d3).symm (fcmp K F (C.comp b v2) k (D.comp g2 g1) g3 (fcmp K F v2 b g1 g2 b2 hb) hz4))
  refine cov_mono K (hF.eqz _ _ z4 m2) (fun d4 g4 ⟨E5, k2, z5, hk2, hz5⟩ => ?_)
  have eG : D.heq (D.comp g4 (D.comp g3 (D.comp g2 g1))) (D.comp (D.comp (D.comp g4 g3) g2) g1) :=
    D.htrans (D.comp_resp (D.hrefl g4) (D.hsymm (D.assoc g3 g2 g1)))
      (D.htrans (D.hsymm (D.assoc g4 (D.comp g3 g2) g1)) (D.comp_resp (D.hsymm (D.assoc g4 g3 g2)) (D.hrefl g1)))
  refine ⟨E5, C.comp k2 (C.comp k (C.comp a u1)), C.comp k2 (C.comp k (C.comp a v1)), z5, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact (FA.obj d4).trans (fcmp K F _ k2 (D.comp g3 (D.comp g2 g1)) g4
      (fcmp K F (C.comp a u1) k (D.comp g2 g1) g3 (fcmp K F u1 a g1 g2 a1 ha) hz4) hz5) (FA.map_resp _ eG)
  · exact (FA'.obj d4).trans (fcmp K F _ k2 (D.comp g3 (D.comp g2 g1)) g4
      (fcmp K F (C.comp a v1) k (D.comp g2 g1) g3 (fcmp K F v1 a g1 g2 b1 ha) hz4) hz5) (FA'.map_resp _ eG)
  · let W := C.comp k2 (C.comp k a)
    exact (P.obj E5).trans (P.map_resp _ (assoc3 k2 k a u1)) ((P.obj E5).trans (P.map_comp W u1 _)
      ((P.obj E5).trans (P.map_eqv W c1) ((P.obj E5).trans ((P.obj E5).symm (P.map_comp W v1 _))
        (P.map_resp _ (C.hsymm (assoc3 k2 k a v1))))))
  · let W' := C.comp k2 (C.comp k b)
    have hu : C.heq (C.comp k2 (C.comp k (C.comp a u1))) (C.comp W' u2) :=
      C.htrans (C.comp_resp (C.hrefl k2) hk) (assoc3 k2 k b u2)
    have hv : C.heq (C.comp W' v2) (C.comp k2 (C.comp k (C.comp a v1))) :=
      C.htrans (C.hsymm (assoc3 k2 k b v2)) (C.hsymm hk2)
    exact (Q.obj E5).trans (Q.map_resp _ hu) ((Q.obj E5).trans (Q.map_comp W' u2 _)
      ((Q.obj E5).trans (Q.map_eqv W' c2) ((Q.obj E5).trans ((Q.obj E5).symm (Q.map_comp W' v2 _))
        (Q.map_resp _ hv))))

end Gt

end Found

#print axioms Found.Gt.locEq_pair
#print axioms Found.Gt.assoc3
