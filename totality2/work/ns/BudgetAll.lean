/-
  ns/BudgetAll.lean — T37 (goal G859c2-s6k, step 2): the budget hypothesis of CondCauchyP (∀ T, Σ_{t<T} b_t ≤ B) from
  a Q bound and the energy inequality, over an ordered ring with ν ≠ 0. With b_t = 2hC·Z_t² (CondEnstP.bE):
    budget_all   Q_t ≤ L (all t), A_t ≥ 0, hν·Σ_{t<T} Z_{t+1} ≤ E (all T), ν²·B = 2CL·(νhZ_0 + E)
                 ⇒ ∀ T, Σ_{t<T} b_t ≤ B,
  for small data with L = 2Q_0 (GlobalEZ) and E from CFLGlobal, uniformly in the cutoff.
  Lean 4 core plus ns/BudgetQ.
-/
import ns.BudgetQ

namespace BudgetAll
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem b_nn (h C : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (t : Nat) : O.nn (bE K h C Z t) :=
  O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ hC (O.nn_sq (Z t)))

theorem sum_step (h C : R) (Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (T : Nat) :
    Le K O.toCone (sumN K (bE K h C Z) T) (sumN K (bE K h C Z) (T + 1)) :=
  ⟨bE K h C Z T, b_nn K O h C Z hh hC T, rfl⟩

/-- **The budget of CondCauchyP from a Q bound and the energy inequality.** -/
theorem budget_all (ν h C L E B : R) (Z A : Nat → R) (hh : O.nn h) (hC : O.nn C) (hν : O.nn ν) (hν0 : ν ≠ K.zero)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hL : O.nn L)
    (hQ : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A t) L)
    (hE : ∀ T, Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => Z (t + 1)) T)) E)
    (hB : K.mul ν (K.mul ν B) = K.mul (K.mul (K.add C C) L) (K.add (K.mul ν (K.mul h (Z 0))) E)) (T : Nat) :
    Le K O.toCone (sumN K (bE K h C Z) T) B := by
  have q := BudgetQ.budget_qe K O ν h C L E Z hh hC hν hZ (BudgetQ.nuZ_le K O ν h L Z A hh hν hA hQ) hL T (hE T)
  rw [← hB] at q
  have q1 := EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 q
  have q2 := EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 q1
  exact le_trans' K O.toCone _ _ _ (sum_step K O h C Z hh hC T) q2

end Gen
end BudgetAll

#print axioms BudgetAll.b_nn
#print axioms BudgetAll.sum_step
#print axioms BudgetAll.budget_all
