/-
  lang/TraceEval — LGL Shimura step E12 (finite trace formula, the operator in closed form). For a finite group
  (list gs) acting on a finite set (complete list xs), the operator R(f) of lang/TraceOp is
      (R(f) φ)(x) = Σ_g f(g) φ(g · x)                                                          (op_eval)
      (R(f) R(f') φ)(x) = Σ_g f(g) Σ_h f'(h) φ(h · (g · x))                                     (op_comp)
  the usual right-regular form of the convolution operator; composition is the convolution of the test functions.
    op_eval, op_comp
  Lean 4 core plus lang/TraceOp, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceOp
import lib.RingTac

namespace TraceEval

open YMChain FiniteRecChain TraceFin TraceOp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **(R(f) φ)(x) = Σ_g f(g) φ(g · x).** -/
theorem op_eval (gs : List G) (xs : List X) (hcx : Complete Rg xs) (act : G → X → X) (f : G → R) (φ : X → R) (x : X) :
    op Rg gs xs act f φ x = sumK Rg (fun g => Rg.mul (f g) (φ (act g x))) gs := by
  unfold op kern
  have e : ∀ y, Rg.mul (sumK Rg (fun g => Rg.mul (f g) (delta Rg (act g x) y)) gs) (φ y)
      = sumK Rg (fun g => Rg.mul (delta Rg y (act g x)) (Rg.mul (f g) (φ y))) gs := fun y => by
    rw [sumK_mul]
    exact sumK_ext Rg _ _ (fun g => by
      rw [delta_symm Rg (act g x) y]
      lib_ring) gs
  refine (sumK_ext Rg _ _ e xs).trans ?_
  rw [sumK_swap Rg (fun y g => Rg.mul (delta Rg y (act g x)) (Rg.mul (f g) (φ y))) gs xs]
  exact sumK_ext Rg _ _ (fun g => pick Rg xs hcx (fun y => Rg.mul (f g) (φ y)) (act g x)) gs

/-- **(R(f) R(f') φ)(x) = Σ_g f(g) Σ_h f'(h) φ(h · (g · x)).** -/
theorem op_comp (gs : List G) (xs : List X) (hcx : Complete Rg xs) (act : G → X → X) (f f' : G → R) (φ : X → R)
    (x : X) :
    op Rg gs xs act f (op Rg gs xs act f' φ) x
      = sumK Rg (fun g => Rg.mul (f g) (sumK Rg (fun h => Rg.mul (f' h) (φ (act h (act g x)))) gs)) gs :=
  (op_eval Rg gs xs hcx act f (op Rg gs xs act f' φ) x).trans
    (sumK_ext Rg _ _ (fun g => by rw [op_eval Rg gs xs hcx act f' φ (act g x)]) gs)

end TraceEval

#print axioms TraceEval.op_eval
#print axioms TraceEval.op_comp
