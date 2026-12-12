/-
  lib/PtProdRot.lean — T46 shared library: the product of linear factors (lib/PtRoots.prodLin) under rotation:
    prodLin_snoc   Π_(l ++ [a]) (x − ·) = (x − a) · Π_l (x − ·)
    prodLin_rot    Π_(l ++ [a]) = Π_(a :: l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjList

namespace LibPtProdRot
open DetChain LibRing LibPolyCRing LibPtFactor LibPtRoots

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem prodLin_snoc (a : R) : ∀ l : List R,
    prodLin K (l ++ [a]) = (polyR K).mul (linT K a) (prodLin K l)
  | [] => rfl
  | b :: l => by
    show (polyR K).mul (linT K b) (prodLin K (l ++ [a])) = (polyR K).mul (linT K a) ((polyR K).mul (linT K b) (prodLin K l))
    rw [prodLin_snoc a l]
    generalize linT K a = u; generalize linT K b = v; generalize prodLin K l = w
    lib_ring

theorem prodLin_rot (a : R) (l : List R) : prodLin K (l ++ [a]) = prodLin K (a :: l) :=
  prodLin_snoc K a l

end LibPtProdRot

#print axioms LibPtProdRot.prodLin_snoc
#print axioms LibPtProdRot.prodLin_rot
