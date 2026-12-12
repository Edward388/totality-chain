/-
  ns/ChebBudget.lean — T37 (goal G859c2-s6g, split of OPEN_LEMMAS_NS.budget_l4h1), over an ordered ring. For a
  marking s of the "large" steps (s t = true ⇒ λ ≤ Z_t, s t = false ⇒ Z_t ≤ λ), Z ≥ 0:
    cheb         λ·#{t < T : s t} ≤ Σ_{t<T} Z_t                       (Chebyshev; with the energy bound
                                                                         hν·Σ Z ≤ E: hνλ·#{large} ≤ E)
    split_budget Σ_{t<T} b_t ≤ 2Cλ·Σ_{t<T} hZ_t + Σ_{t<T, s t} b_t    (b_t = 2hC·Z_t²)
  so the budget reduces to the large steps, whose number is bounded by the energy.
  Lean 4 core plus ns/BudgetSup.
-/
import ns.BudgetSup

namespace ChebBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- #{t < T : s t} as an element of R -/
def cnt (s : Nat → Bool) : Nat → R
  | 0 => K.zero
  | T + 1 => K.add (cnt s T) (cond (s T) K.one K.zero)

/-- Σ_{t<T, s t} f t -/
def sumS (s : Nat → Bool) (f : Nat → R) : Nat → R
  | 0 => K.zero
  | T + 1 => K.add (sumS s f T) (cond (s T) (f T) K.zero)

theorem cheb (s : Nat → Bool) (lam : R) (Z : Nat → R) (hZ : ∀ t, O.nn (Z t))
    (hs : ∀ t, s t = true → Le K O.toCone lam (Z t)) :
    ∀ T, Le K O.toCone (K.mul lam (cnt K s T)) (sumN K Z T)
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul lam K.zero) K.zero = K.zero; lib_ring⟩
  | T + 1 => by
    have ih := cheb s lam Z hZ hs T
    have st : Le K O.toCone (K.mul lam (cond (s T) K.one K.zero)) (Z T) := by
      cases e : s T with
      | true =>
        obtain ⟨d, hd, E⟩ := hs T e
        exact ⟨d, hd, by rw [← E]; show K.add (K.mul lam K.one) d = K.add lam d; lib_ring⟩
      | false => exact ⟨Z T, hZ T, by show K.add (K.mul lam K.zero) (Z T) = Z T; lib_ring⟩
    have a := le_add' K O.toCone _ _ _ _ ih st
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ a
    show K.add (K.mul lam (K.add (cnt K s T) (cond (s T) K.one K.zero))) K.zero
      = K.add (K.mul lam (cnt K s T)) (K.mul lam (cond (s T) K.one K.zero))
    generalize cnt K s T = c
    generalize cond (s T) K.one K.zero = u
    lib_ring

theorem term_one (h C lam z : R) (hh : O.nn h) (hC : O.nn C) (hz : O.nn z) (hl : Le K O.toCone z lam) :
    Le K O.toCone (K.mul (K.add h h) (K.mul C (K.mul z z))) (K.mul (K.mul (K.add C C) lam) (K.mul h z)) := by
  obtain ⟨e, he, E⟩ := hl
  refine ⟨K.mul (K.mul (K.add h h) C) (K.mul z e), O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ hh hh) hC)
    (O.nn_mul _ _ hz he), ?_⟩
  rw [← E]
  lib_ring

theorem split_budget (s : Nat → Bool) (h C lam : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hlam : O.nn lam)
    (hZ : ∀ t, O.nn (Z t)) (hs : ∀ t, s t = false → Le K O.toCone (Z t) lam) :
    ∀ T, Le K O.toCone (sumN K (bE K h C Z) T)
      (K.add (K.mul (K.mul (K.add C C) lam) (sumN K (fun t => K.mul h (Z t)) T)) (sumS K s (bE K h C Z) T))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.add (K.mul _ K.zero) K.zero; lib_ring⟩
  | T + 1 => by
    have ih := split_budget s h C lam Z hh hC hlam hZ hs T
    have st : Le K O.toCone (bE K h C Z T)
        (K.add (K.mul (K.mul (K.add C C) lam) (K.mul h (Z T))) (cond (s T) (bE K h C Z T) K.zero)) := by
      cases e : s T with
      | true =>
        exact ⟨K.mul (K.mul (K.add C C) lam) (K.mul h (Z T)),
          O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ hC hC) hlam) (O.nn_mul _ _ hh (hZ T)),
          by show K.add (bE K h C Z T) _ = K.add _ (bE K h C Z T); generalize bE K h C Z T = b; lib_ring⟩
      | false =>
        obtain ⟨d, hd, E⟩ := term_one K O h C lam (Z T) hh hC (hZ T) (hs T e)
        exact ⟨d, hd, by rw [show K.add (bE K h C Z T) d = K.add (K.mul (K.add h h) (K.mul C (K.mul (Z T) (Z T)))) d from rfl, E]; show _ = K.add _ K.zero; lib_ring⟩
    have a := le_add' K O.toCone _ _ _ _ ih st
    refine le_trans' K O.toCone _ _ _ a ⟨K.zero, O.nn_zero, ?_⟩
    show _ = K.add (K.mul (K.mul (K.add C C) lam) (K.add (sumN K (fun t => K.mul h (Z t)) T) (K.mul h (Z T))))
      (K.add (sumS K s (bE K h C Z) T) (cond (s T) (bE K h C Z T) K.zero))
    generalize sumN K (fun t => K.mul h (Z t)) T = S
    generalize sumS K s (bE K h C Z) T = U
    generalize cond (s T) (bE K h C Z T) K.zero = v
    lib_ring

end Gen
end ChebBudget

#print axioms ChebBudget.cheb
#print axioms ChebBudget.term_one
#print axioms ChebBudget.split_budget
