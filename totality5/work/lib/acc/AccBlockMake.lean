import lib.acc.AccBlockSub
import lib.acc.AccSignQ
/-
  lib/acc/AccBlockMake.lean — T46 shared library, P vs NP cell 5' (round 388, wall W60/depth 3: making blocks).
  From a class E of inputs, a counter grp (completed blocks, position in the current block) cuts E into consecutive
  blocks of exactly L members; the block map blk gives K = (grp n).1 complete blocks with |E| = K L + r, r < L
  (cnt_split). Each block has exactly L members (colsum_one), every block map value is at most K (blk_le), and for a
  form constant mod m on E each block column sum is L times that constant mod m (colsum_const); with 6 | L the bad
  forms vanish on every block (colsum_zero).
    blt_false, tgt_lt, tgt_eq, tgt_gt, grp_inv, cnt_split, blk_le, blk_mem, colsum_one, lst_mem, sum_const, colsum_const, colsum_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccBlockMake
open LibMod
open LibAccMod2Affine (beq_ne)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccBlockSub (colsum)

def stp (L : Nat) (s : Nat × Nat) : Nat × Nat := cond (Nat.beq (s.2 + 1) L) (s.1 + 1, 0) (s.1, s.2 + 1)

def grp (E : Nat → Bool) (L : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | j + 1 => cond (E j) (stp L (grp E L j)) (grp E L j)

def inK (E : Nat → Bool) (L k j : Nat) : Bool := E j && Nat.beq (grp E L j).1 k

def tgt (L k : Nat) (s : Nat × Nat) : Nat := cond (Nat.blt k s.1) L (cond (Nat.beq k s.1) s.2 0)

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases q : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true q) h) (Nat.not_succ_le_self a)

theorem tgt_lt (L k b p : Nat) (h : k < b) : tgt L k (b, p) = L := by
  show cond (Nat.blt k b) L _ = L
  rw [LibAccSignQ.blt_lt h]; rfl

theorem tgt_eq (L b p : Nat) : tgt L b (b, p) = p := by
  show cond (Nat.blt b b) L (cond (Nat.beq b b) p 0) = p
  rw [blt_false (Nat.le_refl b), beq_self]; rfl

theorem tgt_gt (L k b p : Nat) (h : b < k) : tgt L k (b, p) = 0 := by
  show cond (Nat.blt k b) L (cond (Nat.beq k b) p 0) = 0
  rw [blt_false (Nat.le_of_lt h), beq_ne (Nat.ne_of_gt h)]; rfl

/-- **Counter invariant:** members of block k among the first t inputs. -/
theorem grp_inv (E : Nat → Bool) (L k : Nat) (hL : 0 < L) : ∀ t,
    gsum (fun j => cond (inK E L k j) 1 0) t = tgt L k (grp E L t) ∧ (grp E L t).2 < L
  | 0 => by
    refine ⟨?_, hL⟩
    show 0 = cond (Nat.blt k 0) L (cond (Nat.beq k 0) 0 0)
    rw [blt_false (Nat.zero_le k)]
    cases Nat.beq k 0 <;> rfl
  | t + 1 => by
    have ih := grp_inv E L k hL t
    show gsum (fun j => cond (inK E L k j) 1 0) t + cond (E t && Nat.beq (grp E L t).1 k) 1 0
        = tgt L k (cond (E t) (stp L (grp E L t)) (grp E L t))
      ∧ (cond (E t) (stp L (grp E L t)) (grp E L t)).2 < L
    rw [ih.1]
    have hp := ih.2
    cases hE : E t
    · exact ⟨Nat.add_zero _, hp⟩
    · cases hs : grp E L t with
      | mk b p =>
        rw [hs] at hp
        show tgt L k (b, p) + cond (Nat.beq b k) 1 0 = tgt L k (stp L (b, p)) ∧ (stp L (b, p)).2 < L
        cases hq : Nat.beq (p + 1) L
        · have hp1 : p + 1 < L := by
            match Nat.lt_or_ge (p + 1) L with
            | .inl l => exact l
            | .inr g =>
              have e : p + 1 = L := Nat.le_antisymm hp g
              rw [e, beq_self] at hq; exact absurd hq (fun z => Bool.noConfusion z)
          have st : stp L (b, p) = (b, p + 1) := by
            show cond (Nat.beq (p + 1) L) _ _ = _
            rw [hq]; rfl
          rw [st]
          refine ⟨?_, hp1⟩
          match Nat.lt_or_ge k b with
          | .inl l => rw [tgt_lt L k b p l, tgt_lt L k b (p + 1) l, beq_ne (Nat.ne_of_gt l)]; rfl
          | .inr g =>
            match Nat.lt_or_ge b k with
            | .inl l2 => rw [tgt_gt L k b p l2, tgt_gt L k b (p + 1) l2, beq_ne (Nat.ne_of_lt l2)]; rfl
            | .inr g2 =>
              have e : k = b := Nat.le_antisymm g2 g
              subst e
              rw [tgt_eq, tgt_eq, beq_self]; rfl
        · have e : p + 1 = L := Nat.eq_of_beq_eq_true hq
          have st : stp L (b, p) = (b + 1, 0) := by
            show cond (Nat.beq (p + 1) L) _ _ = _
            rw [hq]; rfl
          rw [st]
          refine ⟨?_, hL⟩
          match Nat.lt_or_ge k b with
          | .inl l =>
            rw [tgt_lt L k b p l, tgt_lt L k (b + 1) 0 (Nat.lt_trans l (Nat.lt_succ_self b)), beq_ne (Nat.ne_of_gt l)]; rfl
          | .inr g =>
            match Nat.lt_or_ge b k with
            | .inl l2 =>
              rw [tgt_gt L k b p l2, beq_ne (Nat.ne_of_lt l2)]
              match Nat.lt_or_ge (b + 1) k with
              | .inl l3 => rw [tgt_gt L k (b + 1) 0 l3]; rfl
              | .inr g3 =>
                have e3 : k = b + 1 := Nat.le_antisymm g3 l2
                subst e3
                rw [tgt_eq]; rfl
            | .inr g2 =>
              have e2 : k = b := Nat.le_antisymm g2 g
              subst e2
              rw [tgt_eq, tgt_lt L k (k + 1) 0 (Nat.lt_succ_self k), beq_self]
              exact e

/-- |E| = K L + r with r < L. -/
theorem cnt_split (E : Nat → Bool) (L : Nat) (hL : 0 < L) : ∀ t, cntS E t = (grp E L t).1 * L + (grp E L t).2
  | 0 => by show 0 = 0 * L + 0; rw [Nat.zero_mul]
  | t + 1 => by
    show cntS E t + cond (E t) 1 0 = (cond (E t) (stp L (grp E L t)) (grp E L t)).1 * L
      + (cond (E t) (stp L (grp E L t)) (grp E L t)).2
    rw [cnt_split E L hL t]
    cases E t
    · rfl
    · cases hs : grp E L t with
      | mk b p =>
        show b * L + p + 1 = (stp L (b, p)).1 * L + (stp L (b, p)).2
        cases hq : Nat.beq (p + 1) L
        · show b * L + p + 1 = (cond (Nat.beq (p + 1) L) (b + 1, 0) (b, p + 1)).1 * L + (cond (Nat.beq (p + 1) L) (b + 1, 0) (b, p + 1)).2
          rw [hq]; rfl
        · show b * L + p + 1 = (cond (Nat.beq (p + 1) L) (b + 1, 0) (b, p + 1)).1 * L + (cond (Nat.beq (p + 1) L) (b + 1, 0) (b, p + 1)).2
          rw [hq]
          show b * L + p + 1 = (b + 1) * L + 0
          rw [← Nat.eq_of_beq_eq_true hq]
          lib_nat

/-- block map: complete blocks only. -/
def blk (E : Nat → Bool) (L n j : Nat) : Nat :=
  cond (E j && Nat.blt (grp E L j).1 (grp E L n).1) ((grp E L j).1 + 1) 0

theorem blk_le (E : Nat → Bool) (L n j : Nat) : blk E L n j ≤ (grp E L n).1 := by
  show cond (E j && Nat.blt (grp E L j).1 (grp E L n).1) ((grp E L j).1 + 1) 0 ≤ _
  cases hE : E j
  · exact Nat.zero_le _
  · cases hb : Nat.blt (grp E L j).1 (grp E L n).1
    · exact Nat.zero_le _
    · exact Nat.le_of_ble_eq_true hb

theorem blk_mem (E : Nat → Bool) (L n j k : Nat) (h : Nat.beq (blk E L n j) (k + 1) = true) : E j = true := by
  cases hE : E j
  · have w : Nat.beq (cond (E j && Nat.blt (grp E L j).1 (grp E L n).1) ((grp E L j).1 + 1) 0) (k + 1) = true := h
    rw [hE] at w; exact absurd w (fun z => Bool.noConfusion z)
  · rfl

theorem blk_ind (E : Nat → Bool) (L n k j : Nat) (hk : k < (grp E L n).1) :
    cond (Nat.beq (blk E L n j) (k + 1)) 1 0 = cond (inK E L k j) 1 0 := by
  show cond (Nat.beq (cond (E j && Nat.blt (grp E L j).1 (grp E L n).1) ((grp E L j).1 + 1) 0) (k + 1)) 1 0
    = cond (E j && Nat.beq (grp E L j).1 k) 1 0
  cases E j
  · rfl
  · show cond (Nat.beq (cond (Nat.blt (grp E L j).1 (grp E L n).1) ((grp E L j).1 + 1) 0) (k + 1)) 1 0
      = cond (Nat.beq (grp E L j).1 k) 1 0
    cases hb : Nat.beq (grp E L j).1 k
    · cases Nat.blt (grp E L j).1 (grp E L n).1
      · rfl
      · show cond (Nat.beq ((grp E L j).1 + 1) (k + 1)) 1 0 = 0
        have : Nat.beq ((grp E L j).1 + 1) (k + 1) = Nat.beq (grp E L j).1 k := rfl
        rw [this, hb]; rfl
    · have e : (grp E L j).1 = k := Nat.eq_of_beq_eq_true hb
      rw [e, LibAccSignQ.blt_lt hk]
      show cond (Nat.beq (k + 1) (k + 1)) 1 0 = 1
      rw [beq_self]; rfl

/-- **Each complete block has exactly L members.** -/
theorem colsum_one (E : Nat → Bool) (L n k : Nat) (hL : 0 < L) (hk : k < (grp E L n).1) :
    colsum (fun _ => 1) (blk E L n) n k = L := by
  show gsum (fun j => cond (Nat.beq (blk E L n j) (k + 1)) 1 0) n = L
  rw [gsum_congr _ _ n (fun j _ => blk_ind E L n k j hk), (grp_inv E L k hL n).1]
  cases hs : grp E L n with
  | mk b p => rw [hs] at hk; exact tgt_lt L k b p hk

def lst (E : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (E n) n (lst E n)

theorem lst_mem (E : Nat → Bool) : ∀ n, 0 < cntS E n → E (lst E n) = true ∧ lst E n < n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    show E (cond (E n) n (lst E n)) = true ∧ cond (E n) n (lst E n) < n + 1
    cases hE : E n
    · have h' : 0 < cntS E n := by
        have w : 0 < cntS E n + cond (E n) 1 0 := h
        rw [hE] at w; exact w
      have ih := lst_mem E n h'
      exact ⟨ih.1, Nat.lt_trans ih.2 (Nat.lt_succ_self n)⟩
    · exact ⟨hE, Nat.lt_succ_self n⟩

theorem sum_const (m : Nat) (hm : 0 < m) (P : Nat → Bool) (a : Nat → Nat) (v : Nat) : ∀ n,
    (∀ j, j < n → P j = true → md m (a j) = md m v) →
    md m (gsum (fun j => cond (P j) (a j) 0) n) = md m (gsum (fun j => cond (P j) 1 0) n * v)
  | 0, _ => by show md m 0 = md m (0 * v); rw [Nat.zero_mul]
  | n + 1, h => by
    show md m (gsum (fun j => cond (P j) (a j) 0) n + cond (P n) (a n) 0)
      = md m ((gsum (fun j => cond (P j) 1 0) n + cond (P n) 1 0) * v)
    have e : (gsum (fun j => cond (P j) 1 0) n + cond (P n) 1 0) * v
        = gsum (fun j => cond (P j) 1 0) n * v + cond (P n) 1 0 * v := by
      generalize gsum (fun j => cond (P j) 1 0) n = A
      generalize cond (P n) 1 0 = c
      lib_nat
    rw [e, md_add hm, md_add hm (gsum (fun j => cond (P j) 1 0) n * v),
      sum_const m hm P a v n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    cases hp : P n
    · show md m (md m _ + md m 0) = md m (md m _ + md m (0 * v))
      rw [Nat.zero_mul]
    · show md m (md m _ + md m (a n)) = md m (md m _ + md m (1 * v))
      rw [Nat.one_mul, h n (Nat.lt_succ_self n) hp]

/-- **Block column sums of a form constant mod m on E.** -/
theorem colsum_const (m : Nat) (hm : 0 < m) (E : Nat → Bool) (L n k : Nat) (hL : 0 < L) (hk : k < (grp E L n).1)
    (a : Nat → Nat) (hc : ∀ j j', j < n → j' < n → E j = true → E j' = true → md m (a j) = md m (a j')) :
    md m (colsum a (blk E L n) n k) = md m (L * a (lst E n)) := by
  have cpos : 0 < cntS E n := by
    rw [cnt_split E L hL n]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) hL) (Nat.le_add_right _ _)
  have lm := lst_mem E n cpos
  show md m (gsum (fun j => cond (Nat.beq (blk E L n j) (k + 1)) (a j) 0) n) = _
  rw [sum_const m hm _ a (a (lst E n)) n (fun j hj hp => hc j (lst E n) hj lm.2 (blk_mem E L n j k hp) lm.1)]
  have c1 := colsum_one E L n k hL hk
  have c1' : gsum (fun j => cond (Nat.beq (blk E L n j) (k + 1)) 1 0) n = L := c1
  rw [c1']

/-- **With 6 | L every block column sum of such a form is 0 mod 6.** -/
theorem colsum_zero (E : Nat → Bool) (u n k : Nat) (hu : 0 < u) (hk : k < (grp E (6 * u) n).1) (a : Nat → Nat)
    (hc : ∀ j j', j < n → j' < n → E j = true → E j' = true → md 6 (a j) = md 6 (a j')) :
    md 6 (colsum a (blk E (6 * u) n) n k) = 0 := by
  rw [colsum_const 6 (by decide) E (6 * u) n k (Nat.mul_pos (by decide) hu) hk a hc]
  exact md_zero_of_dvd (by decide) ⟨u * a (lst E n), by lib_nat⟩

end LibAccBlockMake

#print axioms LibAccBlockMake.blt_false
#print axioms LibAccBlockMake.tgt_lt
#print axioms LibAccBlockMake.tgt_eq
#print axioms LibAccBlockMake.tgt_gt
#print axioms LibAccBlockMake.grp_inv
#print axioms LibAccBlockMake.cnt_split
#print axioms LibAccBlockMake.blk_le
#print axioms LibAccBlockMake.blk_mem
#print axioms LibAccBlockMake.blk_ind
#print axioms LibAccBlockMake.colsum_one
#print axioms LibAccBlockMake.lst_mem
#print axioms LibAccBlockMake.sum_const
#print axioms LibAccBlockMake.colsum_const
#print axioms LibAccBlockMake.colsum_zero
