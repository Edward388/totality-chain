/-
  T193. found/Higher2 — 2-categories as a point: E-categories, functors and
  natural transformations (T61) form a strict 2-category up to ≈.
  * Horizontal composition β ∗ α and its naturality.
  * The interchange law (β' ∘ β) ∗ (α' ∘ α) ≈ (β' ∗ α') ∘ (β ∗ α).
  Double, enriched and multicategories/operads and string diagrams are the
  known variations (cited lines).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cat

namespace Found

namespace TwoCat

universe u v u' v' u'' v''

variable {C : ECat.{u, v}} {D : ECat.{u', v'}} {E : ECat.{u'', v''}}

/-- horizontal composition component: H(α_a) ; β_{G a} -/
def hcomp {F G : EFun C D} {H K : EFun D E} (α : NatTr F G) (β : NatTr H K) (a : C.Ob) :
    E.Hom (H.obj (F.obj a)) (K.obj (G.obj a)) :=
  E.comp (H.map (α.app a)) (β.app (G.obj a))

/-- the interchange law -/
theorem interchange {F G G' : EFun C D} {H K K' : EFun D E}
    (α : NatTr F G) (α' : NatTr G G') (β : NatTr H K) (β' : NatTr K K') (a : C.Ob) :
    E.heq (hcomp (NatTr.vcomp α α') (NatTr.vcomp β β') a)
      (E.comp (hcomp α β a) (hcomp α' β' a)) := by
  show E.heq (E.comp (H.map (D.comp (α.app a) (α'.app a))) (E.comp (β.app (G'.obj a)) (β'.app (G'.obj a))))
    (E.comp (E.comp (H.map (α.app a)) (β.app (G.obj a))) (E.comp (K.map (α'.app a)) (β'.app (G'.obj a))))
  exact E.htrans (E.lcong (H.map_comp _ _) _)
    (E.htrans (E.assoc _ _ _)
    (E.htrans (E.rcong _ (E.hsymm (E.assoc _ _ _)))
    (E.htrans (E.rcong _ (E.lcong (β.nat (α'.app a)) _))
    (E.htrans (E.rcong _ (E.assoc _ _ _))
    (E.hsymm (E.assoc _ _ _))))))

/-- horizontal composites are natural -/
theorem hcomp_nat {F G : EFun C D} {H K : EFun D E} (α : NatTr F G) (β : NatTr H K) {a b : C.Ob}
    (f : C.Hom a b) :
    E.heq (E.comp (H.map (F.map f)) (hcomp α β b)) (E.comp (hcomp α β a) (K.map (G.map f))) := by
  show E.heq (E.comp (H.map (F.map f)) (E.comp (H.map (α.app b)) (β.app (G.obj b))))
    (E.comp (E.comp (H.map (α.app a)) (β.app (G.obj a))) (K.map (G.map f)))
  exact E.htrans (E.hsymm (E.assoc _ _ _))
    (E.htrans (E.lcong (E.hsymm (H.map_comp _ _)) _)
    (E.htrans (E.lcong (H.map_resp (α.nat f)) _)
    (E.htrans (E.lcong (H.map_comp _ _) _)
    (E.htrans (E.assoc _ _ _)
    (E.htrans (E.rcong _ (β.nat (G.map f)))
    (E.hsymm (E.assoc _ _ _)))))))

end TwoCat

end Found

#print axioms Found.TwoCat.interchange
#print axioms Found.TwoCat.hcomp_nat
