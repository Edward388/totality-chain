/-
  T84 line. found/WKL — weak König's lemma (the WKL₀ value of the
  comprehension/choice coordinate of reverse mathematics) holds in the full
  ω-model, in the classical point: every infinite binary tree (membership
  at depth n depends only on the first n bits, closed under prefixes) has
  an infinite path.  Derived from the fan theorem (found/Fan).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fan

namespace Found

namespace WKL

open CP Fan

variable (K : Classical') (T : (Nat → Bool) → Nat → Prop)
  (loc : ∀ α β n, (∀ i, i < n → α i = β i) → T α n → T β n)
  (pref : ∀ α n m, m ≤ n → T α n → T α m)

include K loc pref in
/-- weak König's lemma -/
theorem wkl (inf : ∀ N, ∃ α, T α N) : ∃ α, ∀ n, T α n := by
  refine dne K _ (fun hno => ?_)
  have bar : ∀ α, ∃ n, ¬ T α n := fun α => dne K _ (fun h => hno ⟨α, fun n => dne K _ (fun hn => h ⟨n, hn⟩)⟩)
  have locB : ∀ α β n, (∀ i, i < n → α i = β i) → ¬ T α n → ¬ T β n :=
    fun α β n h hn ht => hn (loc β α n (fun i hi => (h i hi).symm) ht)
  match fan K (fun α n => ¬ T α n) locB bar with
  | ⟨N, hN⟩ => match inf N with
    | ⟨α, hα⟩ => match hN α with
      | ⟨n, hn, hb⟩ => exact hb (pref α N n hn hα)

end WKL

end Found

#print axioms Found.WKL.wkl
