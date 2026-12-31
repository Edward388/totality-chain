/-
  lang/TraceInv — LGL Shimura step E12 (finite trace formula, invariant functions). For a finite group (list gs)
  acting on a finite set (complete list xs), an invariant function (φ(g · x) = φ(x) for all g, x) is an eigenfunction
  of every R(f) with eigenvalue the total mass:
      (R(f) φ)(x) = (Σ_g f(g)) φ(x)                                                            (op_inv)
  generalising the constants of lang/TraceConst to all functions constant on orbits (the trivial isotypic part of the
  spectral side), via the closed form of lang/TraceEval.
    op_inv
  Lean 4 core plus lang/TraceEval; proofs by hand, no axioms.
-/
import lang.TraceEval

namespace TraceInv

open YMChain FiniteRecChain TraceFin TraceOp TraceEval

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **an invariant function is an eigenfunction with eigenvalue Σ_g f(g).** -/
theorem op_inv (gs : List G) (xs : List X) (hcx : Complete Rg xs) (act : G → X → X) (f : G → R) (φ : X → R)
    (hφ : ∀ g x, φ (act g x) = φ x) (x : X) :
    op Rg gs xs act f φ x = Rg.mul (sumK Rg f gs) (φ x) := by
  rw [op_eval Rg gs xs hcx act f φ x, sumK_mul Rg (φ x) f gs]
  exact sumK_ext Rg _ _ (fun g => by rw [hφ g x]) gs

end TraceInv

#print axioms TraceInv.op_inv
