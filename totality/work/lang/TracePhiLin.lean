/-
  lang/TracePhiLin — LGL Shimura step E12 (finite trace formula, linearity in the function). The operator R(f) of
  lang/TraceOp is linear in the function it acts on:
      R(f) (φ + ψ) = R(f) φ + R(f) ψ                                                           (op_add)
      R(f) (c φ) = c R(f) φ                                                                    (op_smul)
  so R(f) is an endomorphism of the space of functions on X (with lang/TraceLin it is bilinear in (f, φ)), the linear
  structure needed to speak of its trace and eigenvalues.
    op_add, op_smul
  Lean 4 core plus lang/TraceOp, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceOp
import lib.RingTac

namespace TracePhiLin

open YMChain FiniteRecChain TraceFin TraceOp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **R(f) (φ + ψ) = R(f) φ + R(f) ψ.** -/
theorem op_add (gs : List G) (xs : List X) (act : G → X → X) (f : G → R) (φ ψ : X → R) (x : X) :
    op Rg gs xs act f (fun y => Rg.add (φ y) (ψ y)) x = Rg.add (op Rg gs xs act f φ x) (op Rg gs xs act f ψ x) := by
  unfold op
  refine (sumK_ext Rg _ (fun y => Rg.add (Rg.mul (kern Rg gs act f x y) (φ y)) (Rg.mul (kern Rg gs act f x y) (ψ y))) (fun y => by
    show Rg.mul (kern Rg gs act f x y) (Rg.add (φ y) (ψ y)) = Rg.add (Rg.mul (kern Rg gs act f x y) (φ y)) (Rg.mul (kern Rg gs act f x y) (ψ y))
    lib_ring) xs).trans ?_
  exact sumK_add Rg (fun y => Rg.mul (kern Rg gs act f x y) (φ y)) (fun y => Rg.mul (kern Rg gs act f x y) (ψ y)) xs

/-- **R(f) (c φ) = c R(f) φ.** -/
theorem op_smul (gs : List G) (xs : List X) (act : G → X → X) (f : G → R) (c : R) (φ : X → R) (x : X) :
    op Rg gs xs act f (fun y => Rg.mul c (φ y)) x = Rg.mul c (op Rg gs xs act f φ x) := by
  unfold op
  rw [mul_sumK Rg c (fun y => Rg.mul (kern Rg gs act f x y) (φ y)) xs]
  exact sumK_ext Rg _ _ (fun y => by
    show Rg.mul (kern Rg gs act f x y) (Rg.mul c (φ y)) = Rg.mul c (Rg.mul (kern Rg gs act f x y) (φ y))
    lib_ring) xs

end TracePhiLin

#print axioms TracePhiLin.op_add
#print axioms TracePhiLin.op_smul
