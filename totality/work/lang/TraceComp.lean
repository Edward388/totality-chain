/-
  lang/TraceComp — LGL Shimura step E12 (finite trace formula, the convolution algebra). For a finite group (list gs)
  acting on a finite set (complete list xs) and test functions f, f', the kernels of lang/TraceFin compose as
      Σ_z K_f(x, z) K_f'(z, y) = Σ_g Σ_h f(g) f'(h) [h · (g · x) = y]                      (kern_comp)
  i.e. R(f) R(f') is the operator of the convolution f' * f on the set: the kernels form an algebra and the trace
  formula applies to every product (its trace is Σ_(g, h) f(g) f'(h) #Fix(h g) when act is a group action).
    kern_comp
  Lean 4 core plus lang/TraceFin, lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lang.TraceFin
import lib.RingTac

namespace TraceComp

open YMChain FiniteRecChain TraceFin

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **the composite of two kernels is the kernel of the convolution.** -/
theorem kern_comp (gs : List G) (xs : List X) (hc : Complete Rg xs) (act : G → X → X) (f f' : G → R) (x y : X) :
    sumK Rg (fun z => Rg.mul (kern Rg gs act f x z) (kern Rg gs act f' z y)) xs
      = sumK Rg (fun g => sumK Rg (fun h => Rg.mul (Rg.mul (f g) (f' h)) (delta Rg (act h (act g x)) y)) gs) gs := by
  unfold kern
  have e1 : ∀ z, Rg.mul (sumK Rg (fun g => Rg.mul (f g) (delta Rg (act g x) z)) gs) (sumK Rg (fun h => Rg.mul (f' h) (delta Rg (act h z) y)) gs)
      = sumK Rg (fun g => sumK Rg (fun h => Rg.mul (Rg.mul (f g) (delta Rg (act g x) z)) (Rg.mul (f' h) (delta Rg (act h z) y))) gs) gs := fun z => by
    rw [sumK_mul]
    exact sumK_ext Rg _ _ (fun g => mul_sumK Rg _ _ gs) gs
  rw [sumK_ext Rg _ _ e1 xs]
  rw [sumK_swap Rg (fun z g => sumK Rg (fun h => Rg.mul (Rg.mul (f g) (delta Rg (act g x) z)) (Rg.mul (f' h) (delta Rg (act h z) y))) gs) gs xs]
  refine sumK_ext Rg _ _ (fun g => ?_) gs
  rw [sumK_swap Rg (fun z h => Rg.mul (Rg.mul (f g) (delta Rg (act g x) z)) (Rg.mul (f' h) (delta Rg (act h z) y))) gs xs]
  refine sumK_ext Rg _ _ (fun h => ?_) gs
  have e2 : ∀ z, Rg.mul (Rg.mul (f g) (delta Rg (act g x) z)) (Rg.mul (f' h) (delta Rg (act h z) y))
      = Rg.mul (delta Rg z (act g x)) (Rg.mul (Rg.mul (f g) (f' h)) (delta Rg (act h z) y)) := fun z => by
    rw [delta_symm Rg (act g x) z]
    lib_ring
  rw [sumK_ext Rg _ _ e2 xs]
  exact pick Rg xs hc (fun z => Rg.mul (Rg.mul (f g) (f' h)) (delta Rg (act h z) y)) (act g x)

end TraceComp

#print axioms TraceComp.kern_comp
