/-
  lang/TraceProd — LGL Shimura step E12 (finite trace formula for products). For a group action (act h (act g x) =
  act (m h g) x) of a finite group (list gs) on a finite set (complete list xs), the trace of R(f) R(f') is
      Σ_x Σ_z K_f(x, z) K_f'(z, x) = Σ_g Σ_h f(g) f'(h) #Fix(h g)                                (trace_prod)
  combining the composition of kernels (lang/TraceComp) with the finite trace formula (lang/TraceFin): the geometric
  side of a product is again a weighted sum of fixed-point counts.
    trace_prod
  Lean 4 core plus lang/TraceComp; proofs by hand, no axioms.
-/
import lang.TraceComp

namespace TraceProd

open YMChain FiniteRecChain TraceFin TraceComp

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **tr R(f) R(f') = Σ_(g, h) f(g) f'(h) #Fix(h g).** -/
theorem trace_prod (gs : List G) (xs : List X) (hc : Complete Rg xs) (act : G → X → X) (m : G → G → G)
    (hact : ∀ g h x, act h (act g x) = act (m h g) x) (f f' : G → R) :
    sumK Rg (fun x => sumK Rg (fun z => Rg.mul (kern Rg gs act f x z) (kern Rg gs act f' z x)) xs) xs
      = sumK Rg (fun g => sumK Rg (fun h => Rg.mul (Rg.mul (f g) (f' h)) (fixc Rg xs act (m h g))) gs) gs := by
  rw [sumK_ext Rg _ _ (fun x => kern_comp Rg gs xs hc act f f' x x) xs]
  rw [sumK_swap Rg (fun x g => sumK Rg (fun h => Rg.mul (Rg.mul (f g) (f' h)) (delta Rg (act h (act g x)) x)) gs) gs xs]
  refine sumK_ext Rg _ _ (fun g => ?_) gs
  rw [sumK_swap Rg (fun x h => Rg.mul (Rg.mul (f g) (f' h)) (delta Rg (act h (act g x)) x)) gs xs]
  refine sumK_ext Rg _ _ (fun h => ?_) gs
  unfold fixc
  rw [mul_sumK Rg (Rg.mul (f g) (f' h)) (fun x => delta Rg (act (m h g) x) x) xs]
  exact sumK_ext Rg _ _ (fun x => by rw [hact g h x]) xs

end TraceProd

#print axioms TraceProd.trace_prod
