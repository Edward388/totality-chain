/-
  lib/PtLinT.lean — T46 shared library: the additive polynomial L_c as an element of R[x] (addT; not LibPtFactor.linT = x − a):
    addT c          c_0 x + c_1 x^p + c_2 x^(p^2) + …   (c_0 x + (addT c')(x^p))
    evP_addT        (addT c)(a) = L_c(a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinRootsP

namespace LibPtLinT
open DetChain LibRing LibPolyCRing LibPolyEv LibPtComp LibLinPolyP

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- c_0 x + c_1 x^p + c_2 x^(p^2) + … in R[x]. -/
def addT : List R → Pt K
  | [] => (polyR K).zero
  | c :: cs => (polyR K).add ((polyR K).mul (Cp K c) (Xp K)) (compT K (pw (polyR K) (Xp K) (k + 1)) (addT cs))

theorem evP_addT : ∀ (c : List R) (a : R), evP K a (addT K k c) = linEv K k c a
  | [], _ => rfl
  | c :: cs, a => by
    show evP K a ((polyR K).add _ _) = K.add (K.mul c a) (linEv K k cs (pw K a (k + 1)))
    rw [evP_add, evP_mul, evP_C, evP_X, LibPtEvComp.evP_compT, LibPtFrobRoot.evP_pwX, evP_addT cs]

end LibPtLinT

#print axioms LibPtLinT.evP_addT
