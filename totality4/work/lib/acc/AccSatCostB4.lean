/-
  lib/acc/AccSatCostB4.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  fourth piece of the counted build (AccSatCostB): the per-tuple cost C of AccSatCostB3 for the code-level field vectors
  of AccSeedCode / AccCodeCost (table lookups and comparisons).
    Cc k E N = N + 1 + E·(k+2) + (k+1)·(k+1) + (k+1)    one coefficient of index ≤ N
    coef_le        cost_coef k E j ≤ Cc k E N for j ≤ N
    vec_le         cost_vec k E i n ≤ n · Cc k E (i + n)
    vecsCc, vecs_spec, vecs_le   the vectors of a seed tuple τ with count; count ≤ |τ| · (n · Cc k E n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB3
import lib.acc.AccCodeCost

namespace LibAccSatCostB4
open LibKumTower LibAccFieldTable LibAccFieldBits LibAccSeedCode LibAccCodeCost

/-- the cost bound of one coefficient of index ≤ N. -/
def Cc (k E N : Nat) : Nat := N + 1 + E * (k + 2) + (k + 1) * (k + 1) + (k + 1)

theorem coef_le (k E j N : Nat) (hj : j ≤ N) : cost_coef k E j ≤ Cc k E N := by
  show j + 1 + E * (k + 2) + (tri (k + 1) + (k + 1)) ≤ N + 1 + E * (k + 2) + (k + 1) * (k + 1) + (k + 1)
  have h := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hj 1) (E * (k + 2))) (tri_le (k + 1))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add_right h (k + 1)) (Nat.le_of_eq ?_))
  · generalize tri (k + 1) = a; generalize E * (k + 2) = b; lib_nat
  · generalize E * (k + 2) = b; generalize (k + 1) * (k + 1) = c; lib_nat

theorem Cc_mono (k E N N' : Nat) (h : N ≤ N') : Cc k E N ≤ Cc k E N' :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h 1) _) _) _

theorem vec_le (k E : Nat) : ∀ i n, cost_vec k E i n ≤ n * Cc k E (i + n)
  | _, 0 => Nat.zero_le _
  | i, n + 1 => by
    show cost_coef k E i + cost_vec k E (i + 1) n ≤ (n + 1) * Cc k E (i + (n + 1))
    have e : i + 1 + n = i + (n + 1) := by lib_nat
    have h1 : cost_coef k E i ≤ Cc k E (i + (n + 1)) := coef_le k E i _ (Nat.le_add_right i _)
    have h2 : cost_vec k E (i + 1) n ≤ n * Cc k E (i + (n + 1)) := by rw [← e]; exact vec_le k E (i + 1) n
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    generalize Cc k E (i + (n + 1)) = c
    lib_nat

section
variable {R : Type} (F : FFData R)

/-- the vectors of a seed tuple with the count. -/
def vecsCc (k E n : Nat) : List (Nat × Nat) → List (List Nat) × Nat
  | [] => ([], 0)
  | pr :: τ => ((vecCc F k E pr.1 pr.2 0 n).1 :: (vecsCc k E n τ).1, (vecCc F k E pr.1 pr.2 0 n).2 + (vecsCc k E n τ).2)

theorem vecs_spec (k E n : Nat) : ∀ τ, (vecsCc F k E n τ).1 = vecsC F k E n τ
  | [] => rfl
  | pr :: τ => by
    show (vecCc F k E pr.1 pr.2 0 n).1 :: (vecsCc F k E n τ).1 = vecC F k E pr.1 pr.2 0 n :: vecsC F k E n τ
    rw [vecCost_spec, vecs_spec k E n τ]

theorem vecs_le (k E n : Nat) : ∀ τ : List (Nat × Nat), (vecsCc F k E n τ).2 ≤ τ.length * (n * Cc k E n)
  | [] => Nat.zero_le _
  | pr :: τ => by
    show (vecCc F k E pr.1 pr.2 0 n).2 + (vecsCc F k E n τ).2 ≤ (τ.length + 1) * (n * Cc k E n)
    rw [vecCost_spec]
    have h1 : cost_vec k E 0 n ≤ n * Cc k E n := by
      have := vec_le k E 0 n; rw [Nat.zero_add] at this; exact this
    refine Nat.le_trans (Nat.add_le_add h1 (vecs_le k E n τ)) (Nat.le_of_eq ?_)
    generalize n * Cc k E n = c
    generalize τ.length = l
    lib_nat
end

end LibAccSatCostB4

#print axioms LibAccSatCostB4.coef_le
#print axioms LibAccSatCostB4.Cc_mono
#print axioms LibAccSatCostB4.vec_le
#print axioms LibAccSatCostB4.vecs_spec
#print axioms LibAccSatCostB4.vecs_le
