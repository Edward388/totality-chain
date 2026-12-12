/-
  T333 piece Mot52. found/Mot52 -- the projector of a numerical motive is its identity morphism.

  The projector condition p o p = p (Mot48 Proj) is the statement SameNum p p p (proj_sameNum), so
  p is a morphism from (X, p) to itself on both sides (hom_id): the identity of the motive (X, p)
  in the category of numerical motives. For the zero motive this is the empty correspondence
  (hom_id_zero).
    * proj_sameNum, hom_id, hom_id_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot51

namespace Found.Mot52

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot39 (CorrC)
open Found.Mot48 (Proj NumMot)
open Found.Mot49 (SameNum MotHom zeroMot hom_nil)

section
variable {R : Type} (F : Fld R)

theorem proj_sameNum (X : PVar F.toCRing) (p : CorrC F X X) (h : Proj F X p) : SameNum F X X X p p p := h

/-- The projector is the identity morphism of its motive. -/
theorem hom_id (M : NumMot F) : MotHom F M M M.p :=
  And.intro (proj_sameNum F M.X M.p M.proj) (proj_sameNum F M.X M.p M.proj)

theorem hom_id_zero (X : PVar F.toCRing) : MotHom F (zeroMot F X) (zeroMot F X) [] :=
  hom_nil F (zeroMot F X) (zeroMot F X)

end

end Found.Mot52

#print axioms Found.Mot52.proj_sameNum
#print axioms Found.Mot52.hom_id
#print axioms Found.Mot52.hom_id_zero
