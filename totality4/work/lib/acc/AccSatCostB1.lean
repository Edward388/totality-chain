/-
  lib/acc/AccSatCostB1.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  first piece of the counted build (AccSatCostB): the product seed list prodL' of AccProdBad in the counted model of
  AccTableCost (one count per list cell written; mapL writes |P| cells, the concatenation in bindL copies them once more).
    prodC, prod_val      prodL' with its count: value = prodL' Vs
    prod_cnt             count (V :: Vs) = count Vs + 2·|V|·prodN Vs
    AllPos, prod_le      every layer list nonempty ⇒ count ≤ 2·(|Vs| + 1)·prodN Vs (linear in the output size)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostC

namespace LibAccSatCostB1
open LibAccSmallBias LibAccFqRounds LibAccProdBad

/-- prodL' with its count of written cells. -/
def prodC : List (List (List (List Nat))) → List (List (List (List Nat))) × Nat
  | [] => ([[]], 1)
  | V :: Vs => (bindL (fun τ => mapL (fun σ => τ :: σ) (prodC Vs).1) V, (prodC Vs).2 + 2 * (cntL V * prodN Vs))

theorem prod_val : ∀ Vs, (prodC Vs).1 = prodL' Vs
  | [] => rfl
  | V :: Vs => by
    show bindL (fun τ => mapL (fun σ => τ :: σ) (prodC Vs).1) V = bindL (fun τ => mapL (fun σ => τ :: σ) (prodL' Vs)) V
    rw [prod_val Vs]

theorem prod_cnt (V : List (List (List Nat))) (Vs : List (List (List (List Nat)))) :
    (prodC (V :: Vs)).2 = (prodC Vs).2 + 2 * (cntL V * prodN Vs) := rfl

/-- every layer list is nonempty. -/
def AllPos : List (List (List (List Nat))) → Prop
  | [] => True
  | V :: Vs => 1 ≤ cntL V ∧ AllPos Vs

theorem ar_step (c l v P : Nat) (hv : 1 ≤ v) (hc : c ≤ 2 * (l + 1) * P) :
    c + 2 * (v * P) ≤ 2 * (l + 1 + 1) * (v * P) := by
  have h1 : 2 * (l + 1) * P ≤ 2 * (l + 1) * (v * P) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul P).symm) (Nat.mul_le_mul_right P hv))
  refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hc h1) _) (Nat.le_of_eq ?_)
  generalize v * P = Q
  lib_nat

/-- **Counted product**: linear in the output size. -/
theorem prod_le : ∀ Vs, AllPos Vs → (prodC Vs).2 ≤ 2 * (Vs.length + 1) * prodN Vs
  | [], _ => Nat.le_succ 1
  | _ :: Vs, ⟨hv, hs⟩ => ar_step _ _ _ _ hv (prod_le Vs hs)

end LibAccSatCostB1

#print axioms LibAccSatCostB1.prod_val
#print axioms LibAccSatCostB1.prod_cnt
#print axioms LibAccSatCostB1.ar_step
#print axioms LibAccSatCostB1.prod_le
