/-
  lang/TraceEquiv — LGL Shimura step E12 (finite trace formula, equivariance of the kernel). For a finite group
  (complete list gs), a bijection σ of the group (inverse τ, e.g. σ g = h g h^(−1)) and an injective map u of the set
  (left inverse v, e.g. u = act h) with act (σ g) ∘ u = u ∘ act g:
      K_f(u x, u y) = K_(f ∘ σ)(x, y)                                                          (kern_equiv)
  so translating both arguments of the kernel by h is the same as conjugating the test function: R(f) commutes with
  the action exactly when f is a class function, the invariance used to pass to orbital integrals.
    kern_equiv
  Lean 4 core plus lang/TraceConj; proofs by hand, no axioms.
-/
import lang.TraceConj

namespace TraceEquiv

open YMChain FiniteRecChain TraceFin TraceConj

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **K_f(u x, u y) = K_(f ∘ σ)(x, y).** -/
theorem kern_equiv [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (act : G → X → X) (σ τ : G → G)
    (hst : ∀ g, τ (σ g) = g) (hts : ∀ g, σ (τ g) = g) (u v : X → X) (huv : ∀ x, v (u x) = x)
    (hconj : ∀ g x, act (σ g) (u x) = u (act g x)) (f : G → R) (x y : X) :
    kern Rg gs act f (u x) (u y) = kern Rg gs act (fun g => f (σ g)) x y := by
  unfold kern
  rw [← reindex Rg gs hcg σ τ hst hts (fun g => Rg.mul (f g) (delta Rg (act g (u x)) (u y)))]
  refine sumK_ext Rg _ _ (fun g => ?_) gs
  show Rg.mul (f (σ g)) (delta Rg (act (σ g) (u x)) (u y)) = Rg.mul (f (σ g)) (delta Rg (act g x) y)
  rw [hconj g x, delta_inj Rg u v huv (act g x) y]

end TraceEquiv

#print axioms TraceEquiv.kern_equiv
