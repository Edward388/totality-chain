/-
  lib/PtLinDer.lean — T46 shared library: the derivative of an additive polynomial in characteristic p is the
  constant c_0:  (c_0 x + c_1 x^p + …)' = c_0.
    derT_addT       (addT c)' = Cp (c_0)     (c_0 = 0 for the empty list)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtLinT

namespace LibPtLinDer
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPolyEv LibPtComp LibPtDer LibPtLinT

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

include hc in
/-- **(addT c)' = c_0.** -/
theorem derT_addT : ∀ c : List R, derT K (addT K k c) = Cp K (cf K c 0)
  | [] => (LibPtPow.Cp_zero K).symm
  | c :: cs => by
    show derT K ((polyR K).add _ _) = Cp K c
    rw [derT_add, derT_mul, derT_C, derT_X, LibPtFrobDer.derT_comp_pwX K k hc]
    generalize Cp K c = u; generalize Xp K = w; lib_ring

end LibPtLinDer

#print axioms LibPtLinDer.derT_addT
