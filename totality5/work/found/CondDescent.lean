/-
  T202 line. found/CondDescent — the descent half of the condensed sheaf
  condition, at the level of sets, in the classical point: for a surjection
  f : T → S, maps g : T → X constant on the fibres of f (agreeing on the
  kernel pair T ×_S T) are exactly the maps that factor through f, uniquely
  (pointwise).  With found/Condensed (finite coproducts to products) this is
  the sheaf condition for S ↦ (S → X) in the coherent topology; continuity
  on profinite sets is the remaining part (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ClassicalPoint

namespace Found

namespace CD

open CP

variable (K : Classical') {S T X : Type} (f : T → S) (surj : ∀ s, ∃ t, f t = s)

/-- the descended map: choose a preimage -/
def desc (g : T → X) (s : S) : X := g (K.ch (fun t => f t = s) (surj s))

/-- existence: a fibre-constant map factors through f -/
theorem desc_factor (g : T → X) (hg : ∀ t t', f t = f t' → g t = g t') (t : T) :
    desc K f surj g (f t) = g t :=
  hg _ _ (K.ch_spec (fun t' => f t' = f t) (surj (f t)))

include surj in
/-- uniqueness: two maps agreeing after f agree -/
theorem desc_unique (h h' : S → X) (e : ∀ t, h (f t) = h' (f t)) (s : S) : h s = h' s :=
  match surj s with
  | ⟨t, ht⟩ => by rw [← ht]; exact e t

/-- and every map factoring through f is fibre-constant: the equalizer description -/
theorem factor_const (h : S → X) (t t' : T) (e : f t = f t') : h (f t) = h (f t') := by rw [e]

end CD

end Found

#print axioms Found.CD.desc_factor
#print axioms Found.CD.desc_unique
#print axioms Found.CD.factor_const
