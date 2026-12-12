/-
  T188 line. found/MeasStrong — in the classical point, a measurable κ
  (a κ-complete nonprincipal ultrafilter, found/Measurable) is a strong
  limit: for every λ smaller than κ, κ does not inject (extensionally) into
  the subsets 2^λ.  With regularity (found/Measurable) a measurable κ is
  therefore a regular strong limit — inaccessible when uncountable — the
  first step of the consistency-strength ordering of large cardinals
  (measurable above inaccessible).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Measurable

namespace Found

namespace MeasS

open CP NFP Meas

variable (K : Classical') {κ : Type} (U : Measure κ)

include K U in
/-- measurable cardinals are strong limits -/
theorem strong_limit (Lam : Type) (hL : Smaller Lam κ) :
    ¬ ∃ f : κ → (Lam → Bool), ∀ x y, (∀ a, f x a = f y a) → x = y := fun ⟨f, hf⟩ => by
  -- the majority value at every coordinate
  let maj : Lam → Bool := fun a => dec K (U.mem (fun ξ => f ξ a = true))
  have hA : ∀ a, U.mem (fun ξ => f ξ a = maj a) := fun a => by
    cases hd : dec K (U.mem (fun ξ => f ξ a = true)) with
    | true =>
      have hm := (dec_spec K _).1 hd
      exact U.up (fun ξ h => by show f ξ a = dec K _; rw [hd]; exact h) hm
    | false =>
      have hn : ¬ U.mem (fun ξ => f ξ a = true) := fun h => Bool.noConfusion (hd.symm.trans ((dec_spec K _).2 h))
      have hc := (U.ultra (fun ξ => f ξ a = true)).elim (fun h => (hn h).elim) id
      exact U.up (fun ξ h => by
        show f ξ a = dec K _
        rw [hd]
        cases hfx : f ξ a with
        | true => exact (h hfx).elim
        | false => rfl) hc
  have hC := U.complete Lam (fun a ξ => f ξ a = maj a) hL hA
  have ne : ∃ ξ, ∀ a, f ξ a = maj a := dne K _ (fun hn => U.proper (U.up (fun ξ h => hn ⟨ξ, h⟩) hC))
  match ne with
  | ⟨ξ, hξ⟩ => exact U.nonprincipal ξ (U.up (fun η h => hf _ _ (fun a => (h a).trans (hξ a).symm)) hC)

end MeasS

end Found

#print axioms Found.MeasS.strong_limit
