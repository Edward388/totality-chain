/-
  hodge/PullCauchyL.lean — HODGE goal HC-T3f-2 (the pulled-back term at a point is Cauchy, with derivatives only for
  the directions b < d): as hodge/PullCauchy.pull_cauchy, but the derivative entries are asked to be Cauchy only for
  b < sigma.d, the directions that occur in pullTerm (UnifCont gives nothing for b >= d).
    pull_cauchy_lt    the statement
  Lean 4 core plus hodge/PullCauchy, hodge/PullCloseR. Proofs by hand.
-/
import hodge.PullCauchy
import hodge.PullCloseR

namespace PullCauchyL
open Open.HodgeF LibRat Open.RQ LibCauchy

/-- **The pulled-back term at a fixed point is Cauchy (derivatives for b < d).** -/
theorem pull_cauchy_lt (σ : SSimplex) (τ : FTerm) (t : List Q)
    (hcoef : CauchyC (fun n => τ.coef ((σ.map t).map (fun c => c n))))
    (hder : ∀ b, b < σ.d → ∀ j, CauchyC (nthD (σ.der b t) j zeroC)) :
    CauchyC (fun n => pullTerm σ τ t n) := by
  let G : Nat → Nat → CR := fun j b => nthD (σ.der b t) j zeroC
  let Gb : Nat → Nat → CR := fun j b => fun n => gconj (nthD (σ.der b t) j zeroC n)
  have hrows : ∀ r, r ∈ τ.I.map (fun j => (List.range σ.d).map (G j)) ++
      τ.J.map (fun j => (List.range σ.d).map (Gb j)) → ∀ f, f ∈ r → CauchyC f := by
    intro r hr f hf
    cases PullCauchy.mem_app_or _ _ hr with
    | inl h =>
      obtain ⟨j, _, e⟩ := CauchyDet.mem_map_ex _ τ.I h
      rw [e] at hf
      obtain ⟨b, hb, e2⟩ := CauchyDet.mem_map_ex _ (List.range σ.d) hf
      rw [e2]
      exact hder b (PullCloseR.mem_range σ.d b hb) j
    | inr h =>
      obtain ⟨j, _, e⟩ := CauchyDet.mem_map_ex _ τ.J h
      rw [e] at hf
      obtain ⟨b, hb, e2⟩ := CauchyDet.mem_map_ex _ (List.range σ.d) hf
      rw [e2]
      exact PullCauchy.cauchy_gconj _ (hder b (PullCloseR.mem_range σ.d b hb) j)
  have hd := CauchyDet.cauchy_det σ.d _ hrows
  refine CauchyDet.cauchy_congr _ _ (fun n => ?_) (CauchyOps.cauchy_gmul _ _ hcoef hd)
  show gmul (τ.coef ((σ.map t).map (fun c => c n)))
      (gdet σ.d ((τ.I.map (fun j => (List.range σ.d).map (G j)) ++
        τ.J.map (fun j => (List.range σ.d).map (Gb j))).map (fun r => r.map (fun f => f n))))
    = pullTerm σ τ t n
  rw [PullCauchy.map_app, PullCauchy.rows_ev G σ.d n τ.I, PullCauchy.rows_ev Gb σ.d n τ.J]
  rfl

end PullCauchyL

#print axioms PullCauchyL.pull_cauchy_lt
