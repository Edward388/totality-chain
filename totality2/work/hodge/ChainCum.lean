/-
  hodge/ChainCum.lean — HODGE goal HC-T1d-2c-8c2c-2 (toward the coordinates of a staircase point as overlaps): for a
  chain with a nondecreasing key list ks (the first or the second factor vertex along the chain) and chain weights u,
  the marginal sum of the weights whose key is below i is a cumulative sum of u, at the number of leading keys below i:
      sumLt ks u i = cum u (cntLt ks i)                                   (sum_prefix)
  and the leading block is exactly the set of positions with key below i (lt_of_lt_cnt, ge_of_cnt_le).
    Mono          nondecreasing key list
    sumLt, cntLt  the marginal sum and the length of the leading block of keys below i
    cum_cons      cum (x :: u) (m + 1) = x + cum u m
    sum_ge        all keys >= i: the marginal sum is 0
    sum_prefix    the statement
    lt_of_lt_cnt, mono_ge, ge_of_cnt_le   positions inside and outside the leading block
  Lean 4 core plus hodge/OvlCum. Proofs by hand.
-/
import hodge.OvlCum

namespace ChainCum
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- A nondecreasing list of keys. -/
def Mono : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≤ b ∧ Mono (b :: l)

/-- The sum of the weights whose key is below i. -/
def sumLt : List Nat → List Q → Nat → Q
  | [], _, _ => ratR.zero
  | _ :: _, [], _ => ratR.zero
  | k :: ks, x :: u, i => A (cond (Nat.blt k i) x ratR.zero) (sumLt ks u i)

/-- The length of the leading block of keys below i. -/
def cntLt : List Nat → Nat → Nat
  | [], _ => 0
  | k :: ks, i => cond (Nat.blt k i) (cntLt ks i + 1) 0

theorem mono_tail {a : Nat} {l : List Nat} (h : Mono (a :: l)) : Mono l := by
  cases l with
  | nil => exact True.intro
  | cons b l => exact h.2

theorem mono_head_le {a b : Nat} {l : List Nat} (h : Mono (a :: b :: l)) : a ≤ b := h.1

theorem cum_cons (x : Q) (u : List Q) : ∀ m : Nat, cum (x :: u) (m + 1) = A x (cum u m)
  | 0 => by
    show A (cum (x :: u) 0) (nthD (x :: u) 0 zeroQ) = A x ratR.zero
    show A ratR.zero x = A x ratR.zero
    lib_ring
  | m + 1 => by
    show A (cum (x :: u) (m + 1)) (nthD (x :: u) (m + 1) zeroQ) = A x (A (cum u m) (nthD u m zeroQ))
    rw [cum_cons x u m]
    show A (A x (cum u m)) (nthD u m zeroQ) = A x (A (cum u m) (nthD u m zeroQ))
    lib_ring

theorem blt_false {k i : Nat} (h : i ≤ k) : Nat.blt k i = false := by
  cases hb : Nat.blt k i with
  | false => rfl
  | true =>
    have hl : k + 1 ≤ i := Nat.le_of_ble_eq_true hb
    exact absurd (Nat.le_trans hl h) (Nat.not_succ_le_self k)

theorem lt_of_blt {k i : Nat} (h : Nat.blt k i = true) : k < i := Nat.le_of_ble_eq_true h

/-- **All keys >= i: the marginal sum is 0.** -/
theorem sum_ge (i : Nat) : ∀ (k : Nat) (ks : List Nat) (u : List Q), Mono (k :: ks) → i ≤ k →
    sumLt (k :: ks) u i = ratR.zero
  | k, ks, [], _, _ => rfl
  | k, [], x :: u, _, hk => by
    show A (cond (Nat.blt k i) x ratR.zero) (sumLt [] u i) = ratR.zero
    rw [blt_false hk]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring
  | k, b :: ks, x :: u, hm, hk => by
    show A (cond (Nat.blt k i) x ratR.zero) (sumLt (b :: ks) u i) = ratR.zero
    rw [blt_false hk, sum_ge i b ks u (mono_tail hm) (Nat.le_trans hk (mono_head_le hm))]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **The marginal sum is a cumulative sum.** -/
theorem sum_prefix (i : Nat) : ∀ (ks : List Nat) (u : List Q), Mono ks → ks.length ≤ u.length →
    sumLt ks u i = cum u (cntLt ks i)
  | [], _, _, _ => rfl
  | _ :: _, [], _, hl => absurd hl (Nat.not_succ_le_zero _)
  | k :: ks, x :: u, hm, hl => by
    cases Nat.lt_or_ge k i with
    | inl hlt =>
      have hb : Nat.blt k i = true := Nat.ble_eq_true_of_le hlt
      show A (cond (Nat.blt k i) x ratR.zero) (sumLt ks u i) = cum (x :: u) (cond (Nat.blt k i) (cntLt ks i + 1) 0)
      rw [hb, sum_prefix i ks u (mono_tail hm) (Nat.le_of_succ_le_succ hl)]
      show A x (cum u (cntLt ks i)) = cum (x :: u) (cntLt ks i + 1)
      rw [cum_cons x u]
    | inr hge =>
      rw [sum_ge i k ks (x :: u) hm hge]
      show ratR.zero = cum (x :: u) (cond (Nat.blt k i) (cntLt ks i + 1) 0)
      rw [blt_false hge]
      rfl

/-- **Positions inside the leading block have key below i.** -/
theorem lt_of_lt_cnt (i : Nat) : ∀ (ks : List Nat) (j : Nat), j < cntLt ks i → nthD ks j 0 < i
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | k :: ks, j, h => by
    cases Nat.lt_or_ge k i with
    | inr hge =>
      have h0 : cntLt (k :: ks) i = 0 := by
        show cond (Nat.blt k i) (cntLt ks i + 1) 0 = 0
        rw [blt_false hge]
        rfl
      rw [h0] at h
      exact absurd h (Nat.not_lt_zero j)
    | inl hlt =>
      have h1 : cntLt (k :: ks) i = cntLt ks i + 1 := by
        show cond (Nat.blt k i) (cntLt ks i + 1) 0 = cntLt ks i + 1
        have hb : Nat.blt k i = true := Nat.ble_eq_true_of_le hlt
        rw [hb]
        rfl
      rw [h1] at h
      cases j with
      | zero => exact hlt
      | succ j => exact lt_of_lt_cnt i ks j (Nat.lt_of_succ_lt_succ h)

/-- In a nondecreasing list every entry is at least the head. -/
theorem mono_ge (k : Nat) : ∀ (ks : List Nat), Mono (k :: ks) → ∀ j, j < (k :: ks).length → k ≤ nthD (k :: ks) j 0
  | _, _, 0, _ => Nat.le_refl k
  | [], _, j + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)
  | b :: ks, hm, j + 1, hj =>
    Nat.le_trans (mono_head_le hm) (mono_ge b ks (mono_tail hm) j (Nat.lt_of_succ_lt_succ hj))

/-- **Positions after the leading block have key at least i** (keys nondecreasing). -/
theorem ge_of_cnt_le (i : Nat) : ∀ (ks : List Nat) (j : Nat), Mono ks → cntLt ks i ≤ j → j < ks.length →
    i ≤ nthD ks j 0
  | [], j, _, _, hj => absurd hj (Nat.not_lt_zero j)
  | k :: ks, j, hm, hc, hj => by
    cases Nat.lt_or_ge k i with
    | inr hge => exact Nat.le_trans hge (mono_ge k ks hm j hj)
    | inl hlt =>
      have h1 : cntLt (k :: ks) i = cntLt ks i + 1 := by
        show cond (Nat.blt k i) (cntLt ks i + 1) 0 = cntLt ks i + 1
        have hb : Nat.blt k i = true := Nat.ble_eq_true_of_le hlt
        rw [hb]
        rfl
      rw [h1] at hc
      cases j with
      | zero => exact absurd hc (Nat.not_succ_le_zero _)
      | succ j => exact ge_of_cnt_le i ks j (mono_tail hm) (Nat.le_of_succ_le_succ hc) (Nat.lt_of_succ_lt_succ hj)

end ChainCum

#print axioms ChainCum.Mono
#print axioms ChainCum.sumLt
#print axioms ChainCum.cntLt
#print axioms ChainCum.mono_tail
#print axioms ChainCum.mono_head_le
#print axioms ChainCum.cum_cons
#print axioms ChainCum.blt_false
#print axioms ChainCum.lt_of_blt
#print axioms ChainCum.sum_ge
#print axioms ChainCum.sum_prefix
#print axioms ChainCum.lt_of_lt_cnt
#print axioms ChainCum.ge_of_cnt_le
#print axioms ChainCum.mono_ge
