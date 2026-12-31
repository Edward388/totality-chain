/-
  lib/acc/AccNcEnum.lean — T46 shared library (P vs NP cell 5' round 1715, first part of LibAccGateNorm.gate_norm).
  Enumeration of the indices t < K with p t: the list ncL p K in increasing order, its n-th entry nth, and the
  reindexing of sums: the sum of f over the selected t < K equals the sum of f (nth (ncL p K) j) over j below the
  number of selected indices (sum_sel), every entry is below K and selected (nth_lt, nth_sel). Used to delete the
  fan-in-zero gates of a layer and renumber the others.
    lenN, nth, ncL, lenN_app1, nth_app_lt, nth_app_len, sum_sel, nth_lt, nth_sel, cnt_sel
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkFun

namespace LibAccNcEnum
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)

def lenN : List Nat → Nat
  | [] => 0
  | _ :: l => lenN l + 1

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, j + 1 => nth l j

/-- the selected indices below K, increasing. -/
def ncL (p : Nat → Bool) : Nat → List Nat
  | 0 => []
  | K + 1 => cond (p K) (ncL p K ++ [K]) (ncL p K)

theorem lenN_app1 (a : Nat) : ∀ l : List Nat, lenN (l ++ [a]) = lenN l + 1
  | [] => rfl
  | _ :: l => by
    show lenN (l ++ [a]) + 1 = lenN l + 1 + 1
    rw [lenN_app1 a l]

theorem nth_app_lt (m : List Nat) : ∀ (l : List Nat) (j : Nat), j < lenN l → nth (l ++ m) j = nth l j
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => nth_app_lt m l j (Nat.lt_of_succ_lt_succ h)

theorem nth_app_len (a : Nat) : ∀ l : List Nat, nth (l ++ [a]) (lenN l) = a
  | [] => rfl
  | _ :: l => nth_app_len a l

/-- **reindexing**: the sum over the selected indices equals the sum over their enumeration. -/
theorem sum_sel (p : Nat → Bool) (f : Nat → Nat) : ∀ K,
    gsum (fun t => cond (p t) (f t) 0) K = gsum (fun j => f (nth (ncL p K) j)) (lenN (ncL p K))
  | 0 => rfl
  | K + 1 => by
    show gsum (fun t => cond (p t) (f t) 0) K + cond (p K) (f K) 0 = _
    cases e : p K with
    | false =>
      have h1 : ncL p (K + 1) = ncL p K := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1, sum_sel p f K]; rfl
    | true =>
      have h1 : ncL p (K + 1) = ncL p K ++ [K] := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1, lenN_app1, sum_sel p f K]
      show _ + f K = gsum (fun j => f (nth (ncL p K ++ [K]) j)) (lenN (ncL p K)) + f (nth (ncL p K ++ [K]) (lenN (ncL p K)))
      rw [nth_app_len, gsum_congr (fun j => f (nth (ncL p K ++ [K]) j)) (fun j => f (nth (ncL p K) j)) _
        (fun j hj => by rw [nth_app_lt [K] (ncL p K) j hj])]

theorem nth_lt (p : Nat → Bool) : ∀ K j, j < lenN (ncL p K) → nth (ncL p K) j < K
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | K + 1, j, h => by
    cases e : p K with
    | false =>
      have h1 : ncL p (K + 1) = ncL p K := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1] at h ⊢
      exact Nat.lt_succ_of_lt (nth_lt p K j h)
    | true =>
      have h1 : ncL p (K + 1) = ncL p K ++ [K] := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1] at h ⊢
      rw [lenN_app1] at h
      cases Nat.lt_or_ge j (lenN (ncL p K)) with
      | inl hl => rw [nth_app_lt [K] _ j hl]; exact Nat.lt_succ_of_lt (nth_lt p K j hl)
      | inr hg =>
        have : j = lenN (ncL p K) := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [this, nth_app_len]; exact Nat.lt_succ_self K

theorem nth_sel (p : Nat → Bool) : ∀ K j, j < lenN (ncL p K) → p (nth (ncL p K) j) = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | K + 1, j, h => by
    cases e : p K with
    | false =>
      have h1 : ncL p (K + 1) = ncL p K := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1] at h ⊢
      exact nth_sel p K j h
    | true =>
      have h1 : ncL p (K + 1) = ncL p K ++ [K] := by show cond (p K) _ _ = _; rw [e]; rfl
      rw [h1] at h ⊢
      rw [lenN_app1] at h
      cases Nat.lt_or_ge j (lenN (ncL p K)) with
      | inl hl => rw [nth_app_lt [K] _ j hl]; exact nth_sel p K j hl
      | inr hg =>
        have : j = lenN (ncL p K) := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [this, nth_app_len]; exact e

/-- the number of selected indices. -/
theorem cnt_sel (p : Nat → Bool) (K : Nat) :
    gsum (fun t => cond (p t) 1 0) K = lenN (ncL p K) := by
  rw [sum_sel p (fun _ => 1) K, LibAccAkOracle.gsum_one, Nat.one_mul]

end LibAccNcEnum

#print axioms LibAccNcEnum.lenN_app1
#print axioms LibAccNcEnum.nth_app_lt
#print axioms LibAccNcEnum.nth_app_len
#print axioms LibAccNcEnum.sum_sel
#print axioms LibAccNcEnum.nth_lt
#print axioms LibAccNcEnum.nth_sel
#print axioms LibAccNcEnum.cnt_sel
