/-
  ns/GrowthBudget.lean — T37 (goal G859c2-s6g, route (5) of the force-bound list): a Beale–Kato–Majda-type conditional
  reduction, over an ordered ring. If the enstrophy grows at most by a factor 1 + a_t per step (a_t ≥ 0, the role of
  h‖ω‖_∞) and the growth product Z_0·Π_{s<t}(1 + a_s) stays ≤ λ, then the time budget of CondGlobalP holds:
    prodN        Π_{s<t} (1 + a_s)
    z_prod       Z_{t+1} ≤ (1 + a_t)·Z_t  ⇒  Z_t ≤ Z_0·Π_{s<t}(1 + a_s)
    growth_budget  ν·Σ_{t<T+1} b_t ≤ 2Cλ·(νhZ_0 + E)   (with the energy inequality, as BudgetSup.budget_energy)
  Lean 4 core plus ns/BudgetSup.
-/
import ns.BudgetSup
import ns.RatModel

namespace GrowthBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def prodN (a : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (prodN a n) (K.add K.one (a n))

theorem z_prod (a Z : Nat → R) (ha : ∀ t, O.nn (a t))
    (hg : ∀ t, Le K O.toCone (Z (t + 1)) (K.mul (K.add K.one (a t)) (Z t))) :
    ∀ t, Le K O.toCone (Z t) (K.mul (Z 0) (prodN K a t))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (Z 0) K.zero = K.mul (Z 0) K.one; lib_ring⟩
  | t + 1 => by
    have m := le_mul_nn K O.toCone (K.add K.one (a t)) _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (ha t)) (z_prod a Z ha hg t)
    refine le_trans' K O.toCone _ _ _ (hg t) (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
    show _ = K.mul (Z 0) (K.mul (prodN K a t) (K.add K.one (a t)))
    generalize prodN K a t = P
    lib_ring

/-- **Growth-product reduction of the budget.** -/
theorem growth_budget (h C lam ν E : R) (a Z : Nat → R) (hh : O.nn h) (hC : O.nn C) (hν : O.nn ν)
    (hZ : ∀ t, O.nn (Z t)) (ha : ∀ t, O.nn (a t))
    (hg : ∀ t, Le K O.toCone (Z (t + 1)) (K.mul (K.add K.one (a t)) (Z t)))
    (hG : ∀ t, Le K O.toCone (K.mul (Z 0) (prodN K a t)) lam) (hlam : O.nn lam) (T : Nat)
    (hE : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => Z (t + 1)) T)) E) :
    Le K O.toCone (K.mul ν (sumN K (bE K h C Z) (T + 1)))
      (K.mul (K.mul (K.add C C) lam) (K.add (K.mul ν (K.mul h (Z 0))) E)) :=
  BudgetSup.budget_energy K O h C lam ν E Z hh hC hν hZ
    (fun t => le_trans' K O.toCone _ _ _ (z_prod K O a Z ha hg t) (hG t)) hlam T hE

end Gen
end GrowthBudget

#print axioms GrowthBudget.z_prod
#print axioms GrowthBudget.growth_budget
