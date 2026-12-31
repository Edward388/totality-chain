/-
  lang/TraceAdj — LGL Shimura step E12 (finite trace formula, the adjoint). For a finite group (complete list gs) with
  an inversion inv (inv (inv g) = g) acting on a set (act (inv g) ∘ act g = id = act g ∘ act (inv g)):
      [g · x = y] = [inv g · y = x]                                                           (delta_inv)
      K_f(x, y) = K_(f ∘ inv)(y, x)                                                            (kern_adj)
  so the adjoint of R(f) is R(f*) with f*(g) = f(g^(−1)): for f* = f the kernel is symmetric, the operator self-adjoint,
  and its trace (lang/TraceFin) is a sum of real eigenvalues, the spectral side of the trace formula.
    delta_inv, kern_adj
  Lean 4 core plus lang/TraceFin; proofs by hand, no axioms.
-/
import lang.TraceFin

namespace TraceAdj

open YMChain FiniteRecChain TraceFin

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **[g · x = y] = [g^(−1) · y = x].** -/
theorem delta_inv (act : G → X → X) (inv : G → G) (hl : ∀ g x, act (inv g) (act g x) = x)
    (hr : ∀ g y, act g (act (inv g) y) = y) (g : G) (x y : X) :
    delta Rg (act g x) y = delta Rg (act (inv g) y) x := by
  unfold delta
  by_cases h : act g x = y
  · have h' : act (inv g) y = x := by
      rw [← h]
      exact hl g x
    rw [ite_pos' _ _ h, ite_pos' _ _ h']
  · have h' : ¬ act (inv g) y = x := fun e => h (by
      rw [← e]
      exact hr g y)
    rw [ite_neg' _ _ h, ite_neg' _ _ h']

/-- **the adjoint kernel: K_f(x, y) = K_(f ∘ inv)(y, x).** -/
theorem kern_adj [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (act : G → X → X) (inv : G → G) (hii : ∀ g, inv (inv g) = g)
    (hl : ∀ g x, act (inv g) (act g x) = x) (hr : ∀ g y, act g (act (inv g) y) = y) (f : G → R) (x y : X) :
    kern Rg gs act f x y = kern Rg gs act (fun g => f (inv g)) y x := by
  unfold kern
  rw [← reindex Rg gs hcg inv inv hii hii (fun g => Rg.mul (f (inv g)) (delta Rg (act g y) x))]
  refine sumK_ext Rg _ _ (fun g => ?_) gs
  show Rg.mul (f g) (delta Rg (act g x) y) = Rg.mul (f (inv (inv g))) (delta Rg (act (inv g) y) x)
  rw [hii g, delta_inv Rg act inv hl hr g x y]

end TraceAdj

#print axioms TraceAdj.delta_inv
#print axioms TraceAdj.kern_adj
