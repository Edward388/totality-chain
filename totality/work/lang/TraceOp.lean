/-
  lang/TraceOp — LGL Shimura step E12 (finite trace formula, the operator R(f) and the action). For a finite group
  (complete list gs) acting on a finite set (complete list xs), the operator (R(f) φ)(x) = Σ_y K_f(x, y) φ(y) of
  lang/TraceFin commutes with a bijection u of the set that conjugates the action (act (σ g) ∘ u = u ∘ act g, σ a
  bijection of the group) as soon as the test function is σ-invariant (f ∘ σ = f, a class function for σ = conjugation):
      K_(f ∘ σ)(x, y) = K_f(x, y)                                                              (kern_class)
      (R(f) φ)(u x) = (R(f) (φ ∘ u))(x)                                                        (op_comm)
  so R(f) of a class function is an intertwiner of the action, the operator-level form of lang/TraceEquiv.
    op, kern_class, op_comm
  Lean 4 core plus lang/TraceEquiv; proofs by hand, no axioms.
-/
import lang.TraceEquiv

namespace TraceOp

open YMChain FiniteRecChain TraceFin TraceEquiv

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- the operator R(f) with kernel K_f. -/
def op (gs : List G) (xs : List X) (act : G → X → X) (f : G → R) (φ : X → R) (x : X) : R :=
  sumK Rg (fun y => Rg.mul (kern Rg gs act f x y) (φ y)) xs

/-- **a σ-invariant test function has the same kernel after σ.** -/
theorem kern_class (gs : List G) (act : G → X → X) (σ : G → G) (f : G → R) (hf : ∀ g, f (σ g) = f g) (x y : X) :
    kern Rg gs act (fun g => f (σ g)) x y = kern Rg gs act f x y :=
  sumK_ext Rg _ _ (fun g => by
    show Rg.mul (f (σ g)) (delta Rg (act g x) y) = Rg.mul (f g) (delta Rg (act g x) y)
    rw [hf g]) gs

/-- **R(f) of a σ-invariant f commutes with u: (R(f) φ)(u x) = (R(f) (φ ∘ u))(x).** -/
theorem op_comm [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (xs : List X) (hcx : Complete Rg xs)
    (act : G → X → X) (σ τ : G → G) (hst : ∀ g, τ (σ g) = g) (hts : ∀ g, σ (τ g) = g) (u v : X → X)
    (huv : ∀ x, v (u x) = x) (hvu : ∀ y, u (v y) = y) (hconj : ∀ g x, act (σ g) (u x) = u (act g x))
    (f : G → R) (hf : ∀ g, f (σ g) = f g) (φ : X → R) (x : X) :
    op Rg gs xs act f φ (u x) = op Rg gs xs act f (fun y => φ (u y)) x := by
  unfold op
  rw [← reindex Rg xs hcx u v huv hvu (fun y => Rg.mul (kern Rg gs act f (u x) y) (φ y))]
  refine sumK_ext Rg _ _ (fun y => ?_) xs
  show Rg.mul (kern Rg gs act f (u x) (u y)) (φ (u y)) = Rg.mul (kern Rg gs act f x y) (φ (u y))
  rw [kern_equiv Rg gs hcg act σ τ hst hts u v huv hconj f x y, kern_class Rg gs act σ f hf x y]

end TraceOp

#print axioms TraceOp.op
#print axioms TraceOp.kern_class
#print axioms TraceOp.op_comm
