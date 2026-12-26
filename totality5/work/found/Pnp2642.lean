/-
  T330 piece 2642. found/Pnp2642 -- H67 path (i), piece K6d-1: the hash hit test, both sides.
  For a list S of n-bit strings with K = |S| and the linear hash h_s(x) = rT m x s (Owf32) with a target y, the test
  "some x in S has h_s(x) = y" is the NP test of the approximate counter (OPS 2018 Theorem 18, Stockmeyer; original
  checked for the statement, the proof here is our own second-moment count). Summed over all seeds s and targets y:
    * hit_bound: the hits number at most 2^(mn) K (first moment, Owf33.row_sum);
    * miss_bound: the misses times K K number at most 2^m 2^m 2^(mn) D, with D the number of equal pairs in S
      (D = K for distinct strings; second moment, Owf33.coll_bound).
  So the hit fraction is at most K / 2^m and the miss fraction at most 2^m D / K^2.
    * pt_eq1, pt_eq2, pt_ineq, per_s, hit_le, hit_bound, miss_bound.
  CIC dependence: none.
-/
import found.Pnp2641
import found.Owf34
import found.Owf117
namespace Found.Pnp2642
set_option autoImplicit false
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR sumL_add)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf33 (N row_sum coll_bound)

theorem pt_eq1 (K a X : Nat) : 0 * (K * K) + X * (a * K + a * K) = X * a * K + X * a * K := by lib_nat
theorem pt_eq2 (K a X : Nat) : X * a * (X * a) + K * K = X * X * (a * a) + K * K := by lib_nat
theorem pt_eq0 (K a : Nat) : 1 * (K * K) + 0 * (a * K + a * K) = 0 * 0 * (a * a) + K * K := by lib_nat

/-- Pointwise: an empty bucket pays K K, a full one pays nothing. -/
theorem pt_ineq (K a x : Nat) : bv (Nat.beq x 0) * (K * K) + x * (a * K + a * K) ≤ x * x * (a * a) + K * K := by
  cases x with
  | zero => exact Nat.le_of_eq (pt_eq0 K a)
  | succ x' =>
    show 0 * (K * K) + (x' + 1) * (a * K + a * K) ≤ (x' + 1) * (x' + 1) * (a * a) + K * K
    rw [pt_eq1, <- pt_eq2]
    exact Found.Owf23.amgm ((x' + 1) * a) K

theorem per_eq (E K a Q : Nat) (h : E * (K * K) + K * (a * K + a * K) ≤ Q * (a * a) + a * (K * K)) :
    E * (K * K) + a * (K * K) ≤ Q * (a * a) := by
  apply Found.Owf117.cancel_r _ _ (a * (K * K))
  have e : E * (K * K) + a * (K * K) + a * (K * K) = E * (K * K) + K * (a * K + a * K) := by lib_nat
  rw [e]; exact h

/-- **One seed: the empty buckets times K K, plus 2^m K K, is at most 2^m 2^m times the collision sum.** -/
theorem per_s (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) (s : List Bool)
    (hs : s.length = m * n) :
    count (fun y => Nat.beq (N m S s y) 0) (allBits m) * (count (fun _ => true) S * count (fun _ => true) S) +
      pow2 m * (count (fun _ => true) S * count (fun _ => true) S) ≤
    sumL (fun y => N m S s y * N m S s y) (allBits m) * (pow2 m * pow2 m) := by
  apply per_eq
  have h := sumL_mono
    (fun y => bv (Nat.beq (N m S s y) 0) * (count (fun _ => true) S * count (fun _ => true) S) +
      N m S s y * (pow2 m * count (fun _ => true) S + pow2 m * count (fun _ => true) S))
    (fun y => N m S s y * N m S s y * (pow2 m * pow2 m) + count (fun _ => true) S * count (fun _ => true) S)
    (allBits m) (fun y _ => pt_ineq _ _ _)
  rw [sumL_add, sumL_add, sumL_mulR, sumL_mulR, sumL_mulR, sumL_bv, row_sum m n S hS s hs,
    Found.Owf34.sum_all] at h
  exact h

/-- A hit costs at most the bucket size. -/
theorem hit_le (x : Nat) : bv (!(Nat.beq x 0)) ≤ x := by
  cases x with
  | zero => exact Nat.le_refl 0
  | succ x' => exact Nat.succ_le_succ (Nat.zero_le x')

/-- **The hits, over all seeds and targets, number at most 2^(mn) K.** -/
theorem hit_bound (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) :
    sumL (fun s => count (fun y => !(Nat.beq (N m S s y) 0)) (allBits m)) (allBits (m * n)) ≤
      pow2 (m * n) * count (fun _ => true) S := by
  rw [<- Found.Owf34.sum_all (m * n) (count (fun _ => true) S)]
  apply sumL_mono
  intro s hs
  rw [<- row_sum m n S hS s (allBits_len _ s hs), <- sumL_bv]
  exact sumL_mono _ _ _ (fun y _ => hit_le _)

theorem miss_eq (Em Q D K a H : Nat) (h1 : Em * (K * K) + H * (a * (K * K)) ≤ Q * (a * a))
    (h2 : Q * a ≤ D * (H * a) + K * (K * H)) : Em * (K * K) ≤ a * a * H * D := by
  apply Found.Owf117.cancel_r _ _ (H * (a * (K * K)))
  apply Nat.le_trans h1
  have e1 : Q * (a * a) = Q * a * a := by lib_nat
  have e2 : (D * (H * a) + K * (K * H)) * a = a * a * H * D + H * (a * (K * K)) := by lib_nat
  rw [e1, <- e2]
  exact Nat.mul_le_mul_right a h2

/-- **The misses, over all seeds and targets, times K K, are at most 2^m 2^m 2^(mn) D.** -/
theorem miss_bound (m n : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n) :
    sumL (fun s => count (fun y => Nat.beq (N m S s y) 0) (allBits m)) (allBits (m * n)) *
      (count (fun _ => true) S * count (fun _ => true) S) ≤
    pow2 m * pow2 m * pow2 (m * n) * sumL (fun x => count (fun x' => beqL x' x) S) S := by
  have h1 := sumL_mono
    (fun s => count (fun y => Nat.beq (N m S s y) 0) (allBits m) * (count (fun _ => true) S * count (fun _ => true) S) +
      pow2 m * (count (fun _ => true) S * count (fun _ => true) S))
    (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m) * (pow2 m * pow2 m))
    (allBits (m * n)) (fun s hs => per_s m n S hS s (allBits_len _ s hs))
  rw [sumL_add, sumL_mulR (fun s => count (fun y => Nat.beq (N m S s y) 0) (allBits m)), Found.Owf34.sum_all,
    sumL_mulR (fun s => sumL (fun y => N m S s y * N m S s y) (allBits m))] at h1
  exact miss_eq _ _ _ _ _ _ h1 (coll_bound m n S hS)

end Found.Pnp2642

#print axioms Found.Pnp2642.pt_eq1
#print axioms Found.Pnp2642.pt_eq2
#print axioms Found.Pnp2642.pt_eq0
#print axioms Found.Pnp2642.pt_ineq
#print axioms Found.Pnp2642.per_eq
#print axioms Found.Pnp2642.per_s
#print axioms Found.Pnp2642.hit_le
#print axioms Found.Pnp2642.hit_bound
#print axioms Found.Pnp2642.miss_eq
#print axioms Found.Pnp2642.miss_bound
