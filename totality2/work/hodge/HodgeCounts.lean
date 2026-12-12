/-
  hodge/HodgeCounts.lean — T41 cycle 39: Shioda's condition depends only on the count vector, and the
  converse "symmetric counts ⇒ Hodge" for every m.

  Lean 4 core plus hodge/HodgeIff.
    hodge_of_counts    equal counts (entries in 1..M) ⇒ same Hodge status
    cnt_pairsList      #v in pairsList m l = #v in l + #(m − v) in l   (for 0 < v < m, entries of l in 1..m−1)
    sym_hodge          symmetric counts ⇒ Hodge (odd m, t·b ≢ 0 for units t), through the explicit
                       list pairsList m (lows m a), which has the same counts as a (counts_match).
  With FermatFull/FermatPrimes2 (Hodge ⇒ symmetric): for every prime m ≤ 47 and every n,
  Hodge character ⟺ symmetric count vector ⟺ sum of classes of linear subspaces (Ran).
-/
import hodge.HodgeIff
import bsd.Congruent2pF

namespace HodgeCounts
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain HodgeIff

theorem hodge_of_counts (m M : Nat) (a b : List Nat) (ha : AllIn M a) (hb : AllIn M b)
    (hc : ∀ v, cnt v a = cnt v b) (h : HodgeList m a) : HodgeList m b := by
  intro t ht
  have e := h t ht
  rw [regroup M _ a ha, regroup M _ a ha] at e
  rw [regroup M _ b hb, regroup M _ b hb]
  have l : sumTo M (fun c => cnt (c + 1) b * (2 * (t * (c + 1) % m)))
      = sumTo M (fun c => cnt (c + 1) a * (2 * (t * (c + 1) % m))) :=
    sum_ext _ _ _ (fun c _ => by rw [hc (c + 1)])
  have r : sumTo M (fun c => cnt (c + 1) b * m) = sumTo M (fun c => cnt (c + 1) a * m) :=
    sum_ext _ _ _ (fun c _ => by rw [hc (c + 1)])
  rw [l, r]
  exact e

def lows (m : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => cond (Nat.blt (x + x) m) (x :: lows m l) (lows m l)

def cntNeg (m v : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => ind (m - x) 1 v + cntNeg m v l

theorem cnt_cons (v x : Nat) (l : List Nat) : cnt v (x :: l) = ind x 1 v + cnt v l := rfl

theorem cnt_append (v : Nat) : ∀ a b : List Nat, cnt v (a ++ b) = cnt v a + cnt v b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show ind x 1 v + cnt v (a ++ b) = ind x 1 v + cnt v a + cnt v b
    rw [cnt_append v a b, nadd_assoc]

theorem cnt_pairsList (m v : Nat) : ∀ l : List Nat, cnt v (pairsList m l) = cnt v l + cntNeg m v l
  | [] => rfl
  | x :: l => by
    show cnt v ([x, m - x] ++ pairsList m l) = ind x 1 v + cnt v l + (ind (m - x) 1 v + cntNeg m v l)
    rw [cnt_append, cnt_pairsList m v l]
    show ind x 1 v + (ind (m - x) 1 v + 0) + (cnt v l + cntNeg m v l)
      = ind x 1 v + cnt v l + (ind (m - x) 1 v + cntNeg m v l)
    rw [Nat.add_zero, Congruent2pF.nmid4]

theorem ind_eq (x v : Nat) (h : v = x) : ind x 1 v = 1 := by unfold ind; exact ite_eq_left h
theorem ind_ne (x v : Nat) (h : ¬ v = x) : ind x 1 v = 0 := by unfold ind; exact ite_eq_right h

/-- #v in lows m l: all of #v l if 2v < m, none otherwise. -/
theorem cnt_lows (m v : Nat) : ∀ l : List Nat,
    cnt v (lows m l) = cond (Nat.blt (v + v) m) (cnt v l) 0
  | [] => by cases Nat.blt (v + v) m <;> rfl
  | x :: l => by
    have ih := cnt_lows m v l
    unfold lows
    cases hx : Nat.blt (x + x) m with
    | true =>
      show ind x 1 v + cnt v (lows m l) = cond (Nat.blt (v + v) m) (ind x 1 v + cnt v l) 0
      rw [ih]
      cases Nat.decEq v x with
      | isTrue e => rw [e, hx, ind_eq x x rfl]; rfl
      | isFalse ne =>
        rw [ind_ne x v ne, Nat.zero_add, Nat.zero_add]
    | false =>
      show cnt v (lows m l) = cond (Nat.blt (v + v) m) (ind x 1 v + cnt v l) 0
      rw [ih]
      cases Nat.decEq v x with
      | isTrue e => rw [e, hx]; rfl
      | isFalse ne => rw [ind_ne x v ne, Nat.zero_add]

/-- For x, v ≤ m: m − x = v ⟺ x = m − v. -/
theorem sub_swap (m x v : Nat) (hx : x ≤ m) (hv : v ≤ m) : (v = m - x) ↔ (m - v = x) := by
  constructor
  · intro e
    have h1 := add_sub_of_le' x m hx
    rw [← e] at h1
    have h2 := add_sub_of_le' v m hv
    exact add_left_cancel' v _ _ (h2.trans (h1.symm.trans (nadd_comm x v)))
  · intro e
    have h2 := add_sub_of_le' v m hv
    rw [e] at h2
    have h1 := add_sub_of_le' x m hx
    exact add_left_cancel' x _ _ ((nadd_comm x v).trans (h2.trans h1.symm))

theorem cntNeg_eq (m v : Nat) (hv : v ≤ m) : ∀ l : List Nat, AllIn (m - 1) l → cntNeg m v l = cnt (m - v) l
  | [], _ => rfl
  | x :: l, h => by
    show ind (m - x) 1 v + cntNeg m v l = ind x 1 (m - v) + cnt (m - v) l
    have hxm : x ≤ m := Nat.le_trans h.1.2 (Nat.sub_le m 1)
    rw [cntNeg_eq m v hv l h.2]
    congr 1
    cases Nat.decEq v (m - x) with
    | isTrue e => rw [ind_eq _ _ e, ind_eq _ _ ((sub_swap m x v hxm hv).mp e)]
    | isFalse ne => rw [ind_ne _ _ ne, ind_ne _ _ (fun e' => ne ((sub_swap m x v hxm hv).mpr e'))]

theorem cnt_out (M v : Nat) : ∀ l : List Nat, AllIn M l → (v = 0 ∨ M < v) → cnt v l = 0
  | [], _, _ => rfl
  | x :: l, h, hv => by
    show ind x 1 v + cnt v l = 0
    rw [cnt_out M v l h.2 hv]
    apply ind_ne
    intro e
    rw [e] at hv
    cases hv with
    | inl z => rw [z] at h; exact absurd h.1.1 (Nat.lt_irrefl 0)
    | inr g => exact absurd (Nat.lt_of_lt_of_le g h.1.2) (Nat.lt_irrefl _)

theorem allIn_lows (M m : Nat) : ∀ l : List Nat, AllIn M l → AllIn M (lows m l)
  | [], _ => trivial
  | x :: l, h => by
    unfold lows
    cases Nat.blt (x + x) m with
    | true => exact ⟨h.1, allIn_lows M m l h.2⟩
    | false => exact allIn_lows M m l h.2

theorem allIn_append (M : Nat) : ∀ a b : List Nat, AllIn M a → AllIn M b → AllIn M (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allIn_append M a b ha.2 hb⟩

theorem allIn_pairs (m' : Nat) : ∀ l : List Nat, AllIn m' l → AllIn m' (pairsList (m' + 1) l)
  | [], _ => trivial
  | x :: l, h => by
    apply allIn_append m' [x, m' + 1 - x] _ _ (allIn_pairs m' l h.2)
    refine ⟨h.1, ⟨?_, ?_⟩, trivial⟩
    · -- 0 < m' + 1 − x since x ≤ m'
      have e := add_sub_of_le' x (m' + 1) (Nat.le_succ_of_le h.1.2)
      cases hz : m' + 1 - x with
      | zero => rw [hz, Nat.add_zero] at e; rw [e] at h; exact absurd h.1.2 (Nat.lt_irrefl _)
      | succ k => exact Nat.zero_lt_succ k
    · -- m' + 1 − x ≤ m' since x ≥ 1
      have e := add_sub_of_le' x (m' + 1) (Nat.le_succ_of_le h.1.2)
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_add_lt_add_left (n := x)
      rw [e]
      show m' + 1 < x + (m' + 1)
      rw [nadd_comm x]
      exact Nat.lt_add_of_pos_right h.1.1
theorem allIn_mem (M : Nat) : ∀ l : List Nat, AllIn M l → ∀ b, b ∈ l → 0 < b ∧ b ≤ M
  | [], _, _, hb => by cases hb
  | x :: l, h, b, hb => by
    cases hb with
    | head => exact h.1
    | tail _ hb => exact allIn_mem M l h.2 b hb

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

/-- counts of the explicit pair list agree with a (symmetric counts, odd m). -/
theorem counts_match (m' : Nat) (a : List Nat) (hin : AllIn m' a)
    (hsym : ∀ v, 0 < v → v ≤ m' → cnt v a = cnt (m' + 1 - v) a) (hodd : ∀ v, v + v ≠ m' + 1) (v : Nat)
    (h0 : 0 < v) (hv : v ≤ m') :
    cnt v (pairsList (m' + 1) (lows (m' + 1) a)) = cnt v a := by
  have hl := allIn_lows m' (m' + 1) a hin
  rw [cnt_pairsList, cntNeg_eq (m' + 1) v (Nat.le_succ_of_le hv) _ hl, cnt_lows, cnt_lows]
  have hw := add_sub_of_le' v (m' + 1) (Nat.le_succ_of_le hv)
  generalize hW : m' + 1 - v = w at hw
  -- hw : v + w = m' + 1
  cases hb : Nat.blt (v + v) (m' + 1) with
  | true =>
    have lt := lt_of_blt hb
    cases hb' : Nat.blt (w + w) (m' + 1) with
    | false => rfl
    | true =>
      have lt' := lt_of_blt hb'
      -- v + v < v + w and w + w < v + w impossible together
      have a1 : v < w := Nat.lt_of_add_lt_add_left (n := v) (hw ▸ lt)
      have a2 : w < v := Nat.lt_of_add_lt_add_left (n := w) (by rw [nadd_comm w v, hw]; exact lt')
      exact absurd (Nat.lt_trans a1 a2) (Nat.lt_irrefl v)
  | false =>
    cases hb' : Nat.blt (w + w) (m' + 1) with
    | false =>
      -- v + v ≥ m'+1 and w + w ≥ m'+1 with v + w = m'+1 ⇒ v = w ⇒ v + v = m' + 1
      exfalso
      have nv : ¬ (v + v < m' + 1) := fun h => by rw [show Nat.blt (v + v) (m' + 1) = true from Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
      have nw : ¬ (w + w < m' + 1) := fun h => by rw [show Nat.blt (w + w) (m' + 1) = true from Nat.ble_eq_true_of_le h] at hb'; exact Bool.noConfusion hb'
      cases Nat.lt_or_ge v w with
      | inl l => exact nv (hw ▸ Nat.add_lt_add_left l v)
      | inr g =>
        cases Nat.lt_or_eq_of_le g with
        | inl l => exact nw (by rw [← hw, nadd_comm v w]; exact Nat.add_lt_add_left l w)
        | inr e => exact hodd v (by rw [← hw, ← e])
    | true =>
      show 0 + cnt w a = cnt v a
      rw [Nat.zero_add]
      have w0 : 0 < w := by
        cases w with
        | zero => rw [Nat.add_zero] at hw; rw [hw] at hv; exact absurd hv (Nat.not_succ_le_self m')
        | succ k => exact Nat.zero_lt_succ k
      have wv : w ≤ m' := Nat.le_of_lt_succ (show w < m' + 1 by
        rw [← hw, nadd_comm v w]; exact Nat.lt_add_of_pos_right h0)
      rw [hsym w w0 wv]
      have : m' + 1 - w = v := by
        have t1 := add_sub_of_le' w (m' + 1) (Nat.le_succ_of_le wv)
        exact add_left_cancel' w _ _ (t1.trans (hw.symm.trans (nadd_comm v w)))
      rw [this]

/-- **Symmetric counts ⇒ Hodge** (odd m; every unit t with t·b ≢ 0 for 0 < b < m). -/
theorem sym_hodge (m' : Nat) (a : List Nat) (hin : AllIn m' a)
    (hsym : ∀ v, 0 < v → v ≤ m' → cnt v a = cnt (m' + 1 - v) a) (hodd : ∀ v, v + v ≠ m' + 1)
    (hnz : ∀ b, 0 < b → b ≤ m' → ∀ t, t ∈ FermatPrime.units (m' + 1) → rem (m' + 1) (t * b) ≠ 0) :
    HodgeList (m' + 1) a := by
  have hl := allIn_lows m' (m' + 1) a hin
  have hb := allIn_pairs m' _ hl
  have hp : HodgeList (m' + 1) (pairsList (m' + 1) (lows (m' + 1) a)) :=
    pairs_hodge m' _ (fun b hbm =>
      have r := allIn_mem m' _ hl b hbm
      ⟨Nat.le_succ_of_le r.2, hnz b r.1 r.2⟩)
  apply hodge_of_counts (m' + 1) m' _ a hb hin _ hp
  intro v
  cases Nat.eq_zero_or_pos v with
  | inl z => rw [cnt_out m' v _ hb (Or.inl z), cnt_out m' v _ hin (Or.inl z)]
  | inr pos =>
    cases Nat.lt_or_ge m' v with
    | inl g => rw [cnt_out m' v _ hb (Or.inr g), cnt_out m' v _ hin (Or.inr g)]
    | inr le => exact counts_match m' a hin hsym hodd v pos le

end HodgeCounts

#print axioms HodgeCounts.hodge_of_counts
#print axioms HodgeCounts.cnt_cons
#print axioms HodgeCounts.cnt_append
#print axioms HodgeCounts.cnt_pairsList
#print axioms HodgeCounts.ind_eq
#print axioms HodgeCounts.ind_ne
#print axioms HodgeCounts.cnt_lows
#print axioms HodgeCounts.sub_swap
#print axioms HodgeCounts.cntNeg_eq
#print axioms HodgeCounts.cnt_out
#print axioms HodgeCounts.allIn_lows
#print axioms HodgeCounts.allIn_append
#print axioms HodgeCounts.allIn_pairs
#print axioms HodgeCounts.allIn_mem
#print axioms HodgeCounts.lt_of_blt
#print axioms HodgeCounts.counts_match
#print axioms HodgeCounts.sym_hodge
