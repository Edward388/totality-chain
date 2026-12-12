/-
  ns/ReturnCheb.lean — T37 (goal G859c2-s6g, plan step (3)): small steps come back in every window of length m, by
  Chebyshev and the energy bound. Over an ordered ring; s marks the large steps (s t = true ⇒ λ ≤ Z_t,
  s t = false ⇒ Z_t ≤ λ).
    cnt_all     every step of the window marked  ⇒  #marked = m
    all_or_one  either every i < m is marked, or some i < m is not (constructive search)
    ret_small   if hν·Σ_{i<m} Z_{a+i} ≤ E and not hνλm ≤ E, some step a + i (i < m) has Z ≤ λ
  With QBand (Q ≤ cZ on a band) this supplies the return hypothesis of QReturn on that band.
  Lean 4 core plus ns/ChebBudget.
-/
import ns.ChebBudget

namespace ReturnCheb
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP ChebBudget

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cnt_all (s : Nat → Bool) : ∀ m, (∀ i, i < m → s i = true) → cnt K s m = castN K m
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (cnt K s m) (cond (s m) K.one K.zero) = K.add K.one (castN K m)
    rw [cnt_all s m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
    show K.add (castN K m) K.one = K.add K.one (castN K m)
    generalize castN K m = c
    lib_ring

theorem all_or_one (s : Nat → Bool) : ∀ m, (∀ i, i < m → s i = true) ∨ ∃ i, i < m ∧ s i = false
  | 0 => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | m + 1 => by
    cases all_or_one s m with
    | inr h => obtain ⟨i, hi, e⟩ := h; exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, e⟩
    | inl h =>
      cases e : s m with
      | false => exact Or.inr ⟨m, Nat.lt_succ_self m, e⟩
      | true =>
        exact Or.inl (fun i hi => by
          cases Nat.lt_or_ge i m with
          | inl hl => exact h i hl
          | inr hg =>
            have q : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
            rw [q]; exact e)

/-- **A small step in every window.** -/
theorem ret_small (s : Nat → Bool) (h ν lam E : R) (Z : Nat → R) (a m : Nat) (hh : O.nn h) (hν : O.nn ν)
    (hZ : ∀ t, O.nn (Z t))
    (hs : ∀ t, s t = true → Le K O.toCone lam (Z t)) (hf : ∀ t, s t = false → Le K O.toCone (Z t) lam)
    (hE : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun i => Z (a + i)) m)) E)
    (hgap : ¬ Le K O.toCone (K.mul (K.mul h ν) (K.mul lam (castN K m))) E) :
    ∃ i, i < m ∧ Le K O.toCone (Z (a + i)) lam := by
  cases all_or_one (fun i => s (a + i)) m with
  | inr h1 => obtain ⟨i, hi, e⟩ := h1; exact ⟨i, hi, hf (a + i) e⟩
  | inl h1 =>
    apply absurd _ hgap
    have c := cheb K O (fun i => s (a + i)) lam (fun i => Z (a + i)) (fun i => hZ (a + i))
      (fun i e => hs (a + i) e) m
    rw [cnt_all K (fun i => s (a + i)) m h1] at c
    exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.mul h ν) _ _ (O.nn_mul _ _ hh hν) c) hE

end Gen
end ReturnCheb

#print axioms ReturnCheb.cnt_all
#print axioms ReturnCheb.all_or_one
#print axioms ReturnCheb.ret_small
