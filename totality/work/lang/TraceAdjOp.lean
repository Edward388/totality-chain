/-
  lang/TraceAdjOp — LGL Shimura step E12 (finite trace formula, R(f) is adjoint to R(f*)). For a finite group
  (complete list gs) with an inversion acting on a finite set (complete list xs) as in lang/TraceAdj, the operator of
  lang/TraceOp satisfies, for the bilinear pairing ⟨φ, ψ⟩ = Σ_x φ(x) ψ(x),
      Σ_x (R(f) φ)(x) ψ(x) = Σ_y φ(y) (R(f*) ψ)(y),     f*(g) = f(g^(−1))                        (op_adj)
  so R(f*) is the transpose of R(f); for f* = f the operator is symmetric, as the spectral side of the trace formula
  requires.
    op_adj
  Lean 4 core plus lang/TraceAdj, lang/TraceOp, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceAdj
import lang.TraceOp
import lib.RingTac

namespace TraceAdjOp

open YMChain FiniteRecChain TraceFin TraceAdj TraceOp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **⟨R(f) φ, ψ⟩ = ⟨φ, R(f*) ψ⟩.** -/
theorem op_adj [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (xs : List X) (act : G → X → X) (inv : G → G)
    (hii : ∀ g, inv (inv g) = g) (hl : ∀ g x, act (inv g) (act g x) = x) (hr : ∀ g y, act g (act (inv g) y) = y)
    (f : G → R) (φ ψ : X → R) :
    sumK Rg (fun x => Rg.mul (op Rg gs xs act f φ x) (ψ x)) xs
      = sumK Rg (fun y => Rg.mul (φ y) (op Rg gs xs act (fun g => f (inv g)) ψ y)) xs := by
  unfold op
  have L : sumK Rg (fun x => Rg.mul (sumK Rg (fun y => Rg.mul (kern Rg gs act f x y) (φ y)) xs) (ψ x)) xs
      = sumK Rg (fun x => sumK Rg (fun y => Rg.mul (Rg.mul (kern Rg gs act f x y) (φ y)) (ψ x)) xs) xs :=
    sumK_ext Rg _ _ (fun x => sumK_mul Rg (ψ x) (fun y => Rg.mul (kern Rg gs act f x y) (φ y)) xs) xs
  have Rr : sumK Rg (fun y => Rg.mul (φ y) (sumK Rg (fun x => Rg.mul (kern Rg gs act (fun g => f (inv g)) y x) (ψ x)) xs)) xs
      = sumK Rg (fun y => sumK Rg (fun x => Rg.mul (Rg.mul (kern Rg gs act f x y) (φ y)) (ψ x)) xs) xs :=
    sumK_ext Rg _ _ (fun y => (mul_sumK Rg (φ y) (fun x => Rg.mul (kern Rg gs act (fun g => f (inv g)) y x) (ψ x)) xs).trans
      (sumK_ext Rg _ _ (fun x => by
        rw [← kern_adj Rg gs hcg act inv hii hl hr f x y]
        lib_ring) xs)) xs
  rw [L, Rr]
  exact sumK_swap Rg (fun x y => Rg.mul (Rg.mul (kern Rg gs act f x y) (φ y)) (ψ x)) xs xs

end TraceAdjOp

#print axioms TraceAdjOp.op_adj
