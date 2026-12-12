/-
  hodge/HalfKDec.lean — T41 cycle 913 (goal G610): for every q ≥ 2 and a > 0 the μ_q-orbit character at k = 2a,
    [a + i·2a (i < q)] ⊔ [q·2a − q·a]   at m = 2qa,
  is decomposable: it splits as the complementary pair {(2q − 1)a, a} ⊔ the rest (the rest is balanced because the
  whole is (QFam.qfam_bal) and the pair is (BalAppend.bal_cancel)). Computation (q = 4, 5, k < 40) shows k = 2a is
  among the decomposable cases for every q; this proves it for all q.

  Lean 4 core plus hodge/QFam (qfam_bal, gl), hodge/SplitFalse (split_false, mem_left, mem_right, pair_bal'),
  hodge/QFamHalf (bal_congr), hodge/BalAppend (bal_cancel, tsum_app).
-/
import hodge.SplitFalse
import hodge.QFamHalf

namespace HalfKDec
open Indecomp PermSum QFam SplitFalse BalAppend QFamHalf

theorem gl_snoc (g : Nat → Nat) : ∀ n, gl g (n + 1) = gl (fun i => g (i + 1)) n ++ [g 0]
  | 0 => rfl
  | n + 1 => by
    show g (n + 1) :: gl g (n + 1) = g (n + 1) :: (gl (fun i => g (i + 1)) n ++ [g 0])
    rw [gl_snoc g n]

theorem app_assoc' {α : Type} : ∀ (l1 l2 l3 : List α), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | x :: l1, l2, l3 => by
    show x :: ((l1 ++ l2) ++ l3) = x :: (l1 ++ (l2 ++ l3))
    rw [app_assoc' l1 l2 l3]

theorem mem_all_right : ∀ l : List Nat, (([] : List Nat), l) ∈ splits l
  | [] => mem_nil
  | x :: l => mem_right x l [] l (mem_all_right l)

theorem mem_one_mid (y : Nat) (l2 : List Nat) : ∀ l1 : List Nat, ([y], l1 ++ l2) ∈ splits (l1 ++ y :: l2)
  | [] => mem_left y l2 [] l2 (mem_all_right l2)
  | x :: l1 => mem_right x (l1 ++ y :: l2) [y] (l1 ++ l2) (mem_one_mid y l2 l1)

theorem tsum_mid (m t x y : Nat) (l1 l2 : List Nat) :
    tsum m t (x :: (l1 ++ y :: l2)) = tsum m t ([x, y] ++ (l1 ++ l2)) := by
  show (t * x) % m + tsum m t (l1 ++ y :: l2) = (t * x) % m + ((t * y) % m + tsum m t (l1 ++ l2))
  rw [tsum_app, tsum_app]
  show (t * x) % m + (tsum m t l1 + ((t * y) % m + tsum m t l2)) = (t * x) % m + ((t * y) % m + (tsum m t l1 + tsum m t l2))
  generalize (t * x) % m = u; generalize (t * y) % m = v; generalize tsum m t l1 = s1; generalize tsum m t l2 = s2
  lib_nat

theorem len_mid (x y : Nat) (l1 l2 : List Nat) : (x :: (l1 ++ y :: l2)).length = ([x, y] ++ (l1 ++ l2)).length := by
  show (l1 ++ y :: l2).length + 1 = ([x, y] ++ (l1 ++ l2)).length
  rw [len_app, len_app, len_app]
  show l1.length + (l2.length + 1) + 1 = 2 + (l1.length + l2.length)
  lib_nat

/-- **The k = 2a member of every μ_q-orbit family (q ≥ 2) decomposes.** -/
theorem half_k_dec (r a : Nat) (ha : 0 < a) :
    indec ((r + 2) * (a + a)) (gl (fun i => a + i * (a + a)) (r + 2) ++ [(r + 2) * (a + a) - (r + 2) * a]) = false := by
  have hc := qfam_bal (r + 2) (a + a) a (Nat.succ_pos _) ha (Nat.lt_add_of_pos_right ha)
  generalize hL : (r + 2) * (a + a) - (r + 2) * a = L at hc ⊢
  have e : gl (fun i => a + i * (a + a)) (r + 2) ++ [L]
      = (a + (r + 1) * (a + a)) :: (gl (fun i => a + (i + 1) * (a + a)) r ++ (a + 0 * (a + a)) :: [L]) := by
    show (a + (r + 1) * (a + a)) :: gl (fun i => a + i * (a + a)) (r + 1) ++ [L] = _
    rw [gl_snoc (fun i => a + i * (a + a)) r]
    show (a + (r + 1) * (a + a)) :: ((gl (fun i => a + (i + 1) * (a + a)) r ++ [a + 0 * (a + a)]) ++ [L]) = _
    rw [app_assoc']; rfl
  rw [e] at hc ⊢
  generalize gl (fun i => a + (i + 1) * (a + a)) r = l1 at hc ⊢
  have hA : bal ((r + 2) * (a + a)) [a + (r + 1) * (a + a), a + 0 * (a + a)] = true :=
    pair_bal' _ _ _ (by lib_nat) (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _)) (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _))
  have hAB := bal_congr _ _ _ (fun t => tsum_mid _ t _ _ l1 [L]) (len_mid _ _ l1 [L]) hc
  have hB := bal_cancel _ _ _ hA hAB
  exact split_false _ _ _ _ (mem_left _ _ _ _ (mem_one_mid _ [L] l1)) (fun h => nomatch h)
    (fun h => by cases l1 with
      | nil => exact nomatch h
      | cons _ _ => exact nomatch h) hA hB

end HalfKDec

#print axioms HalfKDec.gl_snoc
#print axioms HalfKDec.mem_one_mid
#print axioms HalfKDec.tsum_mid
#print axioms HalfKDec.half_k_dec
