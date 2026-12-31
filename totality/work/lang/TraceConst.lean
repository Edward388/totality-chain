/-
  lang/TraceConst — LGL Shimura step E12 (finite trace formula, constant functions). For a finite group (list gs)
  acting on a finite set (complete list xs), the operator R(f) of lang/TraceOp sends a constant function to a constant:
      (R(f) c)(x) = (Σ_g f(g)) c                                                               (op_const)
  so the constants form an R(f)-stable line with eigenvalue the total mass Σ_g f(g), the trivial (one-dimensional)
  constituent of the spectral side of the trace formula.
    op_const
  Lean 4 core plus lang/TraceOp, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceOp
import lib.RingTac

namespace TraceConst

open YMChain FiniteRecChain TraceFin TraceOp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **R(f) maps the constant c to the constant (Σ_g f(g)) c.** -/
theorem op_const (gs : List G) (xs : List X) (hcx : Complete Rg xs) (act : G → X → X) (f : G → R) (c : R) (x : X) :
    op Rg gs xs act f (fun _ => c) x = Rg.mul (sumK Rg f gs) c := by
  unfold op kern
  have e : ∀ y, Rg.mul (sumK Rg (fun g => Rg.mul (f g) (delta Rg (act g x) y)) gs) c
      = sumK Rg (fun g => Rg.mul (delta Rg y (act g x)) (Rg.mul (f g) c)) gs := fun y => by
    rw [sumK_mul]
    exact sumK_ext Rg _ _ (fun g => by
      rw [delta_symm Rg (act g x) y]
      lib_ring) gs
  refine (sumK_ext Rg _ _ e xs).trans ?_
  rw [sumK_swap Rg (fun y g => Rg.mul (delta Rg y (act g x)) (Rg.mul (f g) c)) gs xs]
  refine (sumK_ext Rg _ _ (fun g => pick Rg xs hcx (fun _ => Rg.mul (f g) c) (act g x)) gs).trans ?_
  exact (sumK_mul Rg c f gs).symm

end TraceConst

#print axioms TraceConst.op_const
