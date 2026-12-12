/-
  ns/BudgetSup.lean — T37 (goal G859c2-s6j): the time budget of CondGlobalP from a sup bound and the energy
  inequality, over an ordered ring. With b_t = 2hC·Z_t² (CondEnstP.bE), Z_t ≥ 0, Z_t ≤ λ:
    term_le      b_t ≤ 2Cλ·hZ_t
    budget_sup   Σ_{t<T} b_t ≤ 2Cλ·Σ_{t<T} hZ_t
    sum_shift    Σ_{t<T+1} f_t = f_0 + Σ_{t<T} f_{t+1}
    budget_energy  hν·Σ_{t<T} Z_{t+1} ≤ E (CFLGlobal.cfl_global)  ⇒  ν·Σ_{t<T+1} b_t ≤ 2Cλ·(νhZ_0 + E),
  so OPEN_LEMMAS_NS.budget_l4h1 is equivalent, up to the energy bound, to a cutoff-uniform sup bound on Z (for small
  data it holds by GlobalSmallQP: Z ≤ 2Q₀/ν).

  Lean 4 core plus ns/CondEnstP.
-/
import ns.CondEnstP

namespace BudgetSup
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem term_le (h C lam : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (Z t) lam) (t : Nat) :
    Le K O.toCone (bE K h C Z t) (K.mul (K.mul (K.add C C) lam) (K.mul h (Z t))) := by
  obtain ⟨e, he, E⟩ := hl t
  refine ⟨K.mul (K.mul (K.add h h) C) (K.mul (Z t) e), O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ hh hh) hC)
    (O.nn_mul _ _ (hZ t) he), ?_⟩
  rw [← E]
  show K.add (K.mul (K.add h h) (K.mul C (K.mul (Z t) (Z t)))) _ = _
  lib_ring

theorem budget_sup (h C lam : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (Z t) lam) :
    ∀ T, Le K O.toCone (sumN K (bE K h C Z) T) (K.mul (K.mul (K.add C C) lam) (sumN K (fun t => K.mul h (Z t)) T))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul _ K.zero; lib_ring⟩
  | T + 1 => by
    have s := le_add' K O.toCone _ _ _ _ (budget_sup h C lam Z hh hC hZ hl T) (term_le K O h C lam Z hh hC hZ hl T)
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show _ = K.mul (K.mul (K.add C C) lam) (K.add (sumN K (fun t => K.mul h (Z t)) T) (K.mul h (Z T)))
    generalize sumN K (fun t => K.mul h (Z t)) T = S
    lib_ring

theorem sum_shift (f : Nat → R) : ∀ T, sumN K f (T + 1) = K.add (f 0) (sumN K (fun t => f (t + 1)) T)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | T + 1 => by
    show K.add (sumN K f (T + 1)) (f (T + 1)) = K.add (f 0) (K.add (sumN K (fun t => f (t + 1)) T) (f (T + 1)))
    rw [sum_shift f T]; lib_ring

/-- **Budget from a sup bound and the energy inequality.** -/
theorem budget_energy (h C lam ν E : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hν : O.nn ν) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (Z t) lam) (hlam : O.nn lam) (T : Nat)
    (hE : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => Z (t + 1)) T)) E) :
    Le K O.toCone (K.mul ν (sumN K (bE K h C Z) (T + 1)))
      (K.mul (K.mul (K.add C C) lam) (K.add (K.mul ν (K.mul h (Z 0))) E)) := by
  have b := le_mul_nn K O.toCone ν _ _ hν (budget_sup K O h C lam Z hh hC hZ hl (T + 1))
  refine le_trans' K O.toCone _ _ _ b ?_
  have k : O.nn (K.mul (K.add C C) lam) := O.nn_mul _ _ (O.nn_add _ _ hC hC) hlam
  have m := le_mul_nn K O.toCone (K.mul (K.add C C) lam) _ _ k
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (K.mul h (Z 0)))) hE)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
  rw [sum_shift K (fun t => K.mul h (Z t)) T]
  have e : sumN K (fun t => K.mul h (Z (t + 1))) T = K.mul h (sumN K (fun t => Z (t + 1)) T) :=
    (CondEnstP.smul K h (fun t => Z (t + 1)) T).symm
  show K.add (K.mul ν (K.mul (K.mul (K.add C C) lam) (K.add (K.mul h (Z 0)) (sumN K (fun t => K.mul h (Z (t + 1))) T)))) K.zero = _
  rw [e]
  generalize sumN K (fun t => Z (t + 1)) T = S
  lib_ring

end Gen
end BudgetSup

#print axioms BudgetSup.term_le
#print axioms BudgetSup.budget_sup
#print axioms BudgetSup.sum_shift
#print axioms BudgetSup.budget_energy
