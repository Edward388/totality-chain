/-
  lang/TraceLin — LGL Shimura step E12 (finite trace formula, linearity in the test function). The kernel of
  lang/TraceFin is linear in f:
      K_(f + f')(x, y) = K_f(x, y) + K_f'(x, y)                                                (kern_add)
      K_(c f)(x, y) = c K_f(x, y)                                                              (kern_smul)
  so f ↦ R(f) is a linear map from test functions to operators and both sides of the trace formula are linear in f.
    kern_add, kern_smul
  Lean 4 core plus lang/TraceFin, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceFin
import lib.RingTac

namespace TraceLin

open YMChain FiniteRecChain TraceFin

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **the kernel is additive in the test function.** -/
theorem kern_add (gs : List G) (act : G → X → X) (f f' : G → R) (x y : X) :
    kern Rg gs act (fun g => Rg.add (f g) (f' g)) x y = Rg.add (kern Rg gs act f x y) (kern Rg gs act f' x y) := by
  unfold kern
  refine Eq.trans (sumK_ext Rg _ (fun g => Rg.add (Rg.mul (f g) (delta Rg (act g x) y)) (Rg.mul (f' g) (delta Rg (act g x) y))) (fun g => by
    show Rg.mul (Rg.add (f g) (f' g)) (delta Rg (act g x) y) = Rg.add (Rg.mul (f g) (delta Rg (act g x) y)) (Rg.mul (f' g) (delta Rg (act g x) y))
    lib_ring) gs) ?_
  exact sumK_add Rg (fun g => Rg.mul (f g) (delta Rg (act g x) y)) (fun g => Rg.mul (f' g) (delta Rg (act g x) y)) gs

/-- **the kernel is homogeneous in the test function.** -/
theorem kern_smul (gs : List G) (act : G → X → X) (c : R) (f : G → R) (x y : X) :
    kern Rg gs act (fun g => Rg.mul c (f g)) x y = Rg.mul c (kern Rg gs act f x y) := by
  unfold kern
  rw [mul_sumK Rg c (fun g => Rg.mul (f g) (delta Rg (act g x) y)) gs]
  exact sumK_ext Rg _ _ (fun g => by
    show Rg.mul (Rg.mul c (f g)) (delta Rg (act g x) y) = Rg.mul c (Rg.mul (f g) (delta Rg (act g x) y))
    lib_ring) gs

end TraceLin

#print axioms TraceLin.kern_add
#print axioms TraceLin.kern_smul
