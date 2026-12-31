/-
  lib/DetPermList.lean — T46 shared library, cycle 308 (G2b-1): adjacent swaps of row-selection lists.

    swapAt l i       swap positions i, i+1 of l
    nth_swap_*       entries of the swapped list
    wsum l k         Σ_j (k + j) l_j  — swapping a descent (l_i > l_{i+1}) increases it:  wsum (swapAt l i) + l_{i+1} = wsum l + l_i
    wsum_le          entries < n ⇒ wsum l k ≤ (k + |l|)·n·|l|
    incr_id          length n, entries < n, adjacent entries always increasing ⇒ l_i = i
  Lean 4 core only, no axioms.
-/
import lib.DetExpand
import lib.QuartHasse

namespace LibDetPermList
open LibDetExpand

def swapAt : List Nat → Nat → List Nat
  | [], _ => []
  | [a], _ => [a]
  | a :: b :: l, 0 => b :: a :: l
  | a :: b :: l, i + 1 => a :: swapAt (b :: l) i

theorem len_swap : ∀ (l : List Nat) (i : Nat), (swapAt l i).length = l.length
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | a :: b :: l, i + 1 => by show (swapAt (b :: l) i).length + 1 = (b :: l).length + 1; rw [len_swap (b :: l) i]

theorem nth_swap_i : ∀ (l : List Nat) (i : Nat), i + 1 < l.length → nth (swapAt l i) i = nth l (i + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], 0, h => absurd h (Nat.lt_irrefl _)
  | [_], _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, _ => rfl
  | a :: b :: l, i + 1, h => nth_swap_i (b :: l) i (Nat.lt_of_succ_lt_succ h)

theorem nth_swap_i1 : ∀ (l : List Nat) (i : Nat), i + 1 < l.length → nth (swapAt l i) (i + 1) = nth l i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], 0, h => absurd h (Nat.lt_irrefl _)
  | [_], _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, _ => rfl
  | a :: b :: l, i + 1, h => nth_swap_i1 (b :: l) i (Nat.lt_of_succ_lt_succ h)

theorem nth_swap_o : ∀ (l : List Nat) (i j : Nat), j ≠ i → j ≠ i + 1 → nth (swapAt l i) j = nth l j
  | [], _, _, _, _ => rfl
  | [_], 0, _, _, _ => rfl
  | [_], _ + 1, _, _, _ => rfl
  | a :: b :: l, 0, j, h1, h2 => by
    cases j with
    | zero => exact absurd rfl h1
    | succ j' =>
      cases j' with
      | zero => exact absurd rfl h2
      | succ j'' => rfl
  | a :: b :: l, i + 1, j, h1, h2 => by
    cases j with
    | zero => rfl
    | succ j' =>
      exact nth_swap_o (b :: l) i j' (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))

def wsum : List Nat → Nat → Nat
  | [], _ => 0
  | a :: l, k => k * a + wsum l (k + 1)

theorem wsum_swap : ∀ (l : List Nat) (i k : Nat), i + 1 < l.length →
    wsum (swapAt l i) k + nth l (i + 1) = wsum l k + nth l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | [_], 0, _, h => absurd h (Nat.lt_irrefl _)
  | [_], _ + 1, _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | a :: b :: l, 0, k, _ => by
    show k * b + ((k + 1) * a + wsum l (k + 1 + 1)) + b = k * a + ((k + 1) * b + wsum l (k + 1 + 1)) + a
    lib_nat
  | a :: b :: l, i + 1, k, h => by
    show k * a + wsum (swapAt (b :: l) i) (k + 1) + nth (b :: l) (i + 1) = k * a + wsum (b :: l) (k + 1) + nth (b :: l) i
    have := wsum_swap (b :: l) i (k + 1) (Nat.lt_of_succ_lt_succ h)
    rw [show k * a + wsum (swapAt (b :: l) i) (k + 1) + nth (b :: l) (i + 1)
      = k * a + (wsum (swapAt (b :: l) i) (k + 1) + nth (b :: l) (i + 1)) by lib_nat, this]; lib_nat

theorem wsum_le (n : Nat) : ∀ (l : List Nat) (k : Nat), (∀ x, x ∈ l → x < n) → wsum l k ≤ (k + l.length) * n * l.length
  | [], _, _ => Nat.zero_le _
  | a :: l, k, h => by
    have ih := wsum_le n l (k + 1) (fun x hx => h x (.tail _ hx))
    have ha : a ≤ n := Nat.le_of_lt (h a (.head _))
    show k * a + wsum l (k + 1) ≤ (k + (l.length + 1)) * n * (l.length + 1)
    have e1 : k * a ≤ (k + (l.length + 1)) * n := by
      have : k * a ≤ k * n := Nat.mul_le_mul_left k ha
      exact Nat.le_trans this (Nat.mul_le_mul_right n (Nat.le_add_right k _))
    rw [show (k + (l.length + 1)) * n * (l.length + 1) = (k + (l.length + 1)) * n + (k + 1 + l.length) * n * l.length by lib_nat]
    exact Nat.add_le_add e1 ih

theorem nth_mem : ∀ (l : List Nat) (i : Nat), i < l.length → nth l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | _ :: l, i + 1, h => .tail _ (nth_mem l i (Nat.lt_of_succ_lt_succ h))

/-- **An everywhere-increasing selection is the identity.** -/
theorem incr_id (n : Nat) (l : List Nat) (hlen : l.length = n) (hv : ∀ x, x ∈ l → x < n)
    (hinc : ∀ i, i + 1 < n → nth l i < nth l (i + 1)) : ∀ i, i < n → nth l i = i := by
  have lower : ∀ i, i < n → i ≤ nth l i := by
    intro i; induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih => intro hi; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi)) (hinc i hi))
  have upper : ∀ d i, i + d + 1 = n → nth l i + d + 1 ≤ n := by
    intro d; induction d with
    | zero =>
      intro i hi
      have : nth l i < n := hv _ (nth_mem l i (by rw [hlen, ← hi]; exact Nat.lt_succ_self _))
      exact this
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by rw [← hi]; lib_nat)
      have h2 := hinc i (by rw [← hi]; show i + 1 + 1 ≤ i + (d + 1) + 1; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right i d)))
      exact Nat.le_trans (show nth l i + (d + 1) + 1 ≤ nth l (i + 1) + d + 1 by
        rw [show nth l i + (d + 1) + 1 = (nth l i + 1) + d + 1 by lib_nat]
        exact Nat.add_le_add_right (Nat.add_le_add_right h2 d) 1) h1
  intro i hi
  obtain ⟨d, hd⟩ := LibNatSub.le_ex (show i + 1 ≤ n from hi)
  have hu := upper d i (by rw [hd]; lib_nat)
  apply Nat.le_antisymm _ (lower i hi)
  have : nth l i + d + 1 ≤ i + 1 + d := by rw [← hd]; exact hu
  exact LibQuartHasse.le_cancel_l (d + 1) (show d + 1 + nth l i ≤ d + 1 + i by
    rw [show d + 1 + nth l i = nth l i + d + 1 by lib_nat, show d + 1 + i = i + 1 + d by lib_nat]; exact this)

end LibDetPermList

#print axioms LibDetPermList.nth_swap_o
#print axioms LibDetPermList.wsum_swap
#print axioms LibDetPermList.wsum_le
#print axioms LibDetPermList.incr_id

#print axioms LibDetPermList.len_swap
#print axioms LibDetPermList.nth_swap_i
#print axioms LibDetPermList.nth_swap_i1
#print axioms LibDetPermList.nth_mem
