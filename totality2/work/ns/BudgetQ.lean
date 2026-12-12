/-
  ns/BudgetQ.lean — T37 (goal G859c2-s6k): the time budget from a bound on Q (EnstGlobal.Q = νZ + hν²A), over an
  ordered ring, without dividing by ν. With b_t = 2hC·Z_t² (CondEnstP.bE):
    nuZ_le       Q_t ≤ L, A_t ≥ 0  ⇒  νZ_t ≤ L
    term_q       ν·b_t ≤ 2CL·hZ_t
    budget_q     ν·Σ_{t<T} b_t ≤ 2CL·Σ_{t<T} hZ_t
    budget_qe    hν·Σ_{t<T} Z_{t+1} ≤ E  ⇒  ν·ν·Σ_{t<T+1} b_t ≤ 2CL·(νhZ_0 + E).
  With L = 2Q_0 (GlobalEZ.global_ez, small energy × enstrophy) and E the energy bound (CFLGlobal) this is the budget
  of CondCauchyP for small data, uniformly in the cutoff. Lean 4 core plus ns/BudgetSup, ns/EnstGlobal.
-/
import ns.BudgetSup
import ns.EnstGlobal

namespace BudgetQ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem nuZ_le (ν h L : R) (Z A : Nat → R) (hh : O.nn h) (hν : O.nn ν) (hA : ∀ t, O.nn (A t))
    (hQ : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A t) L) (t : Nat) : Le K O.toCone (K.mul ν (Z t)) L := by
  obtain ⟨d, hd, E⟩ := hQ t
  refine ⟨K.add (K.mul (K.mul h (K.mul ν ν)) (A t)) d,
    O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hν)) (hA t)) hd, ?_⟩
  rw [← E]
  show _ = K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))) d
  lib_ring

theorem term_q (ν h C L : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (K.mul ν (Z t)) L) (t : Nat) :
    Le K O.toCone (K.mul ν (bE K h C Z t)) (K.mul (K.mul (K.add C C) L) (K.mul h (Z t))) := by
  obtain ⟨e, he, E⟩ := hl t
  refine ⟨K.mul (K.mul (K.add h h) C) (K.mul (Z t) e), O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ hh hh) hC)
    (O.nn_mul _ _ (hZ t) he), ?_⟩
  rw [← E]
  show K.add (K.mul ν (K.mul (K.add h h) (K.mul C (K.mul (Z t) (Z t))))) _ = _
  lib_ring

theorem budget_q (ν h C L : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (K.mul ν (Z t)) L) :
    ∀ T, Le K O.toCone (K.mul ν (sumN K (bE K h C Z) T)) (K.mul (K.mul (K.add C C) L) (sumN K (fun t => K.mul h (Z t)) T))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul ν K.zero) K.zero = K.mul _ K.zero; lib_ring⟩
  | T + 1 => by
    have s := le_add' K O.toCone _ _ _ _ (budget_q ν h C L Z hh hC hZ hl T) (term_q K O ν h C L Z hh hC hZ hl T)
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
    · show K.add (K.mul ν (K.add (sumN K (bE K h C Z) T) (bE K h C Z T))) K.zero
        = K.add (K.mul ν (sumN K (bE K h C Z) T)) (K.mul ν (bE K h C Z T))
      generalize sumN K (bE K h C Z) T = S
      generalize bE K h C Z T = b
      lib_ring
    · show _ = K.mul (K.mul (K.add C C) L) (K.add (sumN K (fun t => K.mul h (Z t)) T) (K.mul h (Z T)))
      generalize sumN K (fun t => K.mul h (Z t)) T = S
      lib_ring

/-- **Budget from a Q bound and the energy inequality.** -/
theorem budget_qe (ν h C L E : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hν : O.nn ν) (hZ : ∀ t, O.nn (Z t))
    (hl : ∀ t, Le K O.toCone (K.mul ν (Z t)) L) (hL : O.nn L) (T : Nat)
    (hE : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => Z (t + 1)) T)) E) :
    Le K O.toCone (K.mul ν (K.mul ν (sumN K (bE K h C Z) (T + 1))))
      (K.mul (K.mul (K.add C C) L) (K.add (K.mul ν (K.mul h (Z 0))) E)) := by
  have b := le_mul_nn K O.toCone ν _ _ hν (budget_q K O ν h C L Z hh hC hZ hl (T + 1))
  refine le_trans' K O.toCone _ _ _ b ?_
  have k : O.nn (K.mul (K.add C C) L) := O.nn_mul _ _ (O.nn_add _ _ hC hC) hL
  have m := le_mul_nn K O.toCone (K.mul (K.add C C) L) _ _ k
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (K.mul h (Z 0)))) hE)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
  rw [BudgetSup.sum_shift K (fun t => K.mul h (Z t)) T]
  have e : sumN K (fun t => K.mul h (Z (t + 1))) T = K.mul h (sumN K (fun t => Z (t + 1)) T) :=
    (CondEnstP.smul K h (fun t => Z (t + 1)) T).symm
  show K.add (K.mul ν (K.mul (K.mul (K.add C C) L) (K.add (K.mul h (Z 0)) (sumN K (fun t => K.mul h (Z (t + 1))) T)))) K.zero = _
  rw [e]
  generalize sumN K (fun t => Z (t + 1)) T = S
  lib_ring

end Gen
end BudgetQ

#print axioms BudgetQ.nuZ_le
#print axioms BudgetQ.term_q
#print axioms BudgetQ.budget_q
#print axioms BudgetQ.budget_qe
