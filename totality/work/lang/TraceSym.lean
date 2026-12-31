/-
  lang/TraceSym — LGL Shimura step E12 (finite trace formula, symmetric operators). For a finite group with an
  inversion acting on a finite set (as in lang/TraceAdjOp) and a test function with f(g^(−1)) = f(g):
      Σ_x (R(f) φ)(x) ψ(x) = Σ_y φ(y) (R(f) ψ)(y)                                               (op_sym)
  so R(f) is symmetric for the pairing Σ_x φ(x) ψ(x): over the reals its eigenvalues are real and the spectral side of
  the trace formula is a sum over an orthogonal eigenbasis.
    op_sym
  Lean 4 core plus lang/TraceAdjOp; proofs by hand, no axioms.
-/
import lang.TraceAdjOp

namespace TraceSym

open YMChain FiniteRecChain TraceFin TraceOp TraceAdjOp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **for f* = f, R(f) is symmetric.** -/
theorem op_sym [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (xs : List X) (act : G → X → X) (inv : G → G)
    (hii : ∀ g, inv (inv g) = g) (hl : ∀ g x, act (inv g) (act g x) = x) (hr : ∀ g y, act g (act (inv g) y) = y)
    (f : G → R) (hf : ∀ g, f (inv g) = f g) (φ ψ : X → R) :
    sumK Rg (fun x => Rg.mul (op Rg gs xs act f φ x) (ψ x)) xs
      = sumK Rg (fun y => Rg.mul (φ y) (op Rg gs xs act f ψ y)) xs := by
  rw [op_adj Rg gs hcg xs act inv hii hl hr f φ ψ]
  refine sumK_ext Rg _ _ (fun y => ?_) xs
  show Rg.mul (φ y) (op Rg gs xs act (fun g => f (inv g)) ψ y) = Rg.mul (φ y) (op Rg gs xs act f ψ y)
  unfold op
  exact congrArg (Rg.mul (φ y)) (sumK_ext Rg _ _ (fun x => by rw [kern_class Rg gs act inv f hf y x]) xs)

end TraceSym

#print axioms TraceSym.op_sym
