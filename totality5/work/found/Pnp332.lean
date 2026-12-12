/-
  T330 piece 332. found/Pnp332 -- the branching search beats exhaustive search by any constant
  factor (route W, algorithmic side).

  T k x = 15^k x (T_eq). Bernoulli (Pnp221 bern with u = 15, q = 1) gives 15^k (15 + k) <= 15 * 16^k,
  so k >= 240 c forces 16 c 15^k <= 16^k (beats). With Pnp331 cn_fast: on a 3-CNF over 4k + r
  variables (r <= 3) and k >= 240 c, c times the number of calls of the search (plus one) is at most
  16^k = 2^(4k), the number of assignments of the first 4k variables (cn_beats).
    * T_eq, beats, cn_beats.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp331

namespace Found.Pnp332

open Found.RootComp (CNF)
open Found.Pnp328 (Dist VB)
open Found.Pnp330 (T)
open Found.Pnp331 (cn cn_fast)
open Found.Pnp221 (bern)
open Found.Owf10 (mul_cancel_le)

theorem T_eq : forall k x, T k x = 15 ^ k * x
  | 0, x => by
    show x = 1 * x
    lib_nat
  | k + 1, x => by
    show 15 * T k x = 15 ^ k * 15 * x
    rw [T_eq k x]
    lib_nat

/-- For k >= 240 c: 16 c 15^k <= 16^k. -/
theorem beats (c k : Nat) (hk : 240 * c <= k) : 16 * c * 15 ^ k <= 16 ^ k := by
  have b := bern 15 1 k
  have e1 : (15 + 1) ^ k * 15 = 15 * 16 ^ k := Nat.mul_comm (16 ^ k) 15
  have h1 : 15 ^ k * (240 * c) <= 15 ^ k * (15 + k * 1) :=
    Nat.mul_le_mul (Nat.le_refl _) (Nat.le_trans hk (by
      have e : 15 + k * 1 = k + 15 := by lib_nat
      rw [e]
      exact Nat.le_add_right k 15))
  have e2 : 15 ^ k * (240 * c) = 15 * (16 * c * 15 ^ k) := by lib_nat
  rw [e2] at h1
  exact mul_cancel_le 15 _ _ (Nat.le_add_left 1 14) (Nat.le_trans h1 (e1 ▸ b))

/-- On a 3-CNF over 4k + r variables with k >= 240 c, c times the calls of the search is at most 16^k. -/
theorem cn_beats (F : CNF) (c k r : Nat) (hr : r <= 3) (hk : 240 * c <= k)
    (hF : forall C, C ∈ F -> Dist C /\ VB (4 * k + r) C /\ C.length <= 3) (t : Nat) :
    c * (cn F t (fun _ => none) + 1) <= 16 ^ k := by
  have h := Nat.mul_le_mul (Nat.le_refl c) (cn_fast F k r hr hF t)
  rw [T_eq] at h
  have e : c * (15 ^ k * 8 + 15 ^ k * 8) = 16 * c * 15 ^ k := by lib_nat
  rw [e] at h
  exact Nat.le_trans h (beats c k hk)

end Found.Pnp332

#print axioms Found.Pnp332.T_eq
#print axioms Found.Pnp332.beats
#print axioms Found.Pnp332.cn_beats
