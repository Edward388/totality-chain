/-
  lang/TraceConj — LGL Shimura step E12 (finite trace formula, conjugacy invariance of the geometric side). For a
  finite set (complete list xs) and a bijection σ of it (inverse τ) intertwining two elements, act g' ∘ σ = σ ∘ act g
  (e.g. σ = act h and g' = h g h^(−1)):
      [σ a = σ b] = [a = b]                                                                   (delta_inj)
      #Fix(g') = #Fix(g)                                                                       (fix_conj)
  so in the finite trace formula Σ_x K_f(x, x) = Σ_g f(g) #Fix(g) (lang/TraceFin) the fixed-point count is a class
  function: grouping g by conjugacy class gives Σ_(classes γ) (Σ_(g ∈ γ) f(g)) #Fix(γ), the orbital-integral form.
    delta_inj, fix_conj
  Lean 4 core plus lang/TraceFin; proofs by hand, no axioms.
-/
import lang.TraceFin

namespace TraceConj

open YMChain FiniteRecChain TraceFin

variable {R : Type} (Rg : DetChain.CRing R) {G X : Type} [DecidableEq X]

/-- **an injective map preserves the indicator [a = b].** -/
theorem delta_inj (σ τ : X → X) (hst : ∀ x, τ (σ x) = x) (a b : X) : delta Rg (σ a) (σ b) = delta Rg a b := by
  unfold delta
  by_cases h : a = b
  · rw [ite_pos' _ _ h, ite_pos' _ _ (congrArg σ h)]
  · have hn : ¬ σ a = σ b := fun e => by
      have e2 := congrArg τ e
      rw [hst, hst] at e2
      exact h e2
    rw [ite_neg' _ _ h, ite_neg' _ _ hn]

/-- **conjugate elements have the same number of fixed points.** -/
theorem fix_conj (xs : List X) (hc : Complete Rg xs) (act : G → X → X) (g g' : G) (σ τ : X → X)
    (hst : ∀ x, τ (σ x) = x) (hts : ∀ y, σ (τ y) = y) (hconj : ∀ x, act g' (σ x) = σ (act g x)) :
    fixc Rg xs act g' = fixc Rg xs act g := by
  unfold fixc
  rw [← reindex Rg xs hc σ τ hst hts (fun x => delta Rg (act g' x) x)]
  refine sumK_ext Rg _ _ (fun y => ?_) xs
  show delta Rg (act g' (σ y)) (σ y) = delta Rg (act g y) y
  rw [hconj y]
  exact delta_inj Rg σ τ hst (act g y) y

end TraceConj

#print axioms TraceConj.delta_inj
#print axioms TraceConj.fix_conj
