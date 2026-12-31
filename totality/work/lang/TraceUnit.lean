/-
  lang/TraceUnit — LGL Shimura step E12 (finite trace formula, the unit of the convolution algebra). For a finite group
  (complete list gs) with an element e acting trivially (act e x = x) and the test function δ_e:
      K_(δ_e)(x, y) = [x = y]                                                                  (kern_unit)
      Σ_x K_(δ_e)(x, x) = Σ_x 1 = #X                                                           (trace_unit)
  so R(δ_e) is the identity operator and the trace formula (lang/TraceFin) at f = δ_e counts the points of X.
    delta_self, kern_unit, trace_unit
  Lean 4 core plus lang/TraceFin; proofs by hand, no axioms.
-/
import lang.TraceFin

namespace TraceUnit

open YMChain FiniteRecChain TraceFin

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **[x = x] = 1.** -/
theorem delta_self (x : X) : delta Rg x x = Rg.one := by
  unfold delta
  exact ite_pos' _ _ rfl

/-- **R(δ_e) is the identity: K_(δ_e)(x, y) = [x = y].** -/
theorem kern_unit [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (act : G → X → X) (e : G)
    (he : ∀ x, act e x = x) (x y : X) :
    kern Rg gs act (fun g => delta Rg g e) x y = delta Rg x y := by
  unfold kern
  exact (pick Rg gs hcg (fun g => delta Rg (act g x) y) e).trans (congrArg (fun z => delta Rg z y) (he x))

/-- **the trace of R(δ_e) is the number of points.** -/
theorem trace_unit [DecidableEq G] (gs : List G) (hcg : Complete Rg gs) (xs : List X) (act : G → X → X) (e : G)
    (he : ∀ x, act e x = x) :
    sumK Rg (fun x => kern Rg gs act (fun g => delta Rg g e) x x) xs = sumK Rg (fun _ => Rg.one) xs :=
  sumK_ext Rg _ _ (fun x => (kern_unit Rg gs hcg act e he x x).trans (delta_self Rg x)) xs

end TraceUnit

#print axioms TraceUnit.delta_self
#print axioms TraceUnit.kern_unit
#print axioms TraceUnit.trace_unit
