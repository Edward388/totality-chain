/-
  lang/TraceFin — LGL Shimura step E12 (Arthur–Selberg trace formula), the finite model: a finite group (list gs) acting
  on a finite set (list xs) by act, and a test function f on the group. The operator R(f) φ (x) = Σ_g f(g) φ(g · x) has
  kernel K_f(x, y) = Σ_g f(g) [g · x = y], and its trace (the spectral side) equals the geometric side
      Σ_x K_f(x, x) = Σ_g f(g) · #Fix(g)                                                     (trace_formula)
  over any commutative ring; with f = 1 this is the Burnside count Σ_x #Stab(x) = Σ_g #Fix(g)          (burnside)
  The compact-quotient case of E12 (no continuous spectrum) has this shape with X = Γ\G; grouping the g by
  conjugacy class turns the right side into a sum of orbital integrals.
    kern, fixc, trace_formula, burnside
  Lean 4 core plus FiniteRecChain; proofs by hand, no axioms.
-/
import FiniteRecChain

namespace TraceFin

open YMChain FiniteRecChain

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- the kernel of R(f): K_f(x, y) = Σ_g f(g) [g · x = y]. -/
def kern (gs : List G) (act : G → X → X) (f : G → R) (x y : X) : R :=
  sumK Rg (fun g => Rg.mul (f g) (delta Rg (act g x) y)) gs

/-- the number of fixed points of g, as a ring element. -/
def fixc (xs : List X) (act : G → X → X) (g : G) : R :=
  sumK Rg (fun x => delta Rg (act g x) x) xs

/-- **the finite trace formula: Σ_x K_f(x, x) = Σ_g f(g) #Fix(g).** -/
theorem trace_formula (gs : List G) (xs : List X) (act : G → X → X) (f : G → R) :
    sumK Rg (fun x => kern Rg gs act f x x) xs = sumK Rg (fun g => Rg.mul (f g) (fixc Rg xs act g)) gs := by
  unfold kern fixc
  rw [sumK_swap Rg (fun x g => Rg.mul (f g) (delta Rg (act g x) x)) gs xs]
  exact sumK_ext Rg _ _ (fun g => (mul_sumK Rg (f g) (fun x => delta Rg (act g x) x) xs).symm) gs

/-- **Burnside: Σ_x #Stab(x) = Σ_g #Fix(g) (f = 1).** -/
theorem burnside (gs : List G) (xs : List X) (act : G → X → X) :
    sumK Rg (fun x => kern Rg gs act (fun _ => Rg.one) x x) xs = sumK Rg (fun g => Rg.mul Rg.one (fixc Rg xs act g)) gs :=
  trace_formula Rg gs xs act (fun _ => Rg.one)

end TraceFin

#print axioms TraceFin.kern
#print axioms TraceFin.fixc
#print axioms TraceFin.trace_formula
#print axioms TraceFin.burnside
