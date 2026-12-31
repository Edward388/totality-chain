/-
  hodge/ChainBlk.lean — HODGE goal HC-T1d-2c-8c2c-3b (toward the coordinates of a staircase point as overlaps): along
  a chain whose first-factor keys vs and second-factor keys ws are nondecreasing and whose consecutive vertices
  (v_j, w_j), (v_(j+1), w_(j+1)) are different, the positions with v_j = i form the block
  [cntLt vs i, cntLt vs (i + 1)) and those with w_j = r form [cntLt ws r, cntLt ws (r + 1)); two such blocks meet in at
  most one position: hi <= lo + 1 for lo at least both lower ends and hi at most both upper ends. With hodge/OvlIdx
  this makes every coordinate of a staircase point an overlap of two cumulative intervals.
    cnt_le_len   cntLt ks i <= length ks
    val_eq       positions in [cntLt ks i, cntLt ks (i + 1)) have key i
    blk_le       the statement
  Lean 4 core plus hodge/ChainCum. Proofs by hand.
-/
import hodge.ChainCum

namespace ChainBlk
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip CumLip ChainCum

/-- The leading block is no longer than the list. -/
theorem cnt_le_len (i : Nat) : ∀ ks : List Nat, cntLt ks i ≤ ks.length
  | [] => Nat.le_refl 0
  | k :: ks => by
    cases Nat.lt_or_ge k i with
    | inl hlt =>
      show cond (Nat.blt k i) (cntLt ks i + 1) 0 ≤ ks.length + 1
      have hb : Nat.blt k i = true := Nat.ble_eq_true_of_le hlt
      rw [hb]
      exact Nat.succ_le_succ (cnt_le_len i ks)
    | inr hge =>
      show cond (Nat.blt k i) (cntLt ks i + 1) 0 ≤ ks.length + 1
      rw [ChainCum.blt_false hge]
      exact Nat.zero_le _

/-- **Positions in the i-th block have key i.** -/
theorem val_eq (i : Nat) (ks : List Nat) (j : Nat) (hm : Mono ks) (h1 : cntLt ks i ≤ j) (h2 : j < cntLt ks (i + 1)) :
    nthD ks j 0 = i :=
  Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_lt_cnt (i + 1) ks j h2))
    (ge_of_cnt_le i ks j hm h1 (Nat.lt_of_lt_of_le h2 (cnt_le_len (i + 1) ks)))

/-- **Two blocks meet in at most one position.** -/
theorem blk_le (vs ws : List Nat) (i r lo hi : Nat) (hv : Mono vs) (hw : Mono ws)
    (hd : ∀ j, j + 1 < vs.length → ¬ (nthD vs j 0 = nthD vs (j + 1) 0 ∧ nthD ws j 0 = nthD ws (j + 1) 0))
    (l1 : cntLt vs i ≤ lo) (l2 : cntLt ws r ≤ lo) (u1 : hi ≤ cntLt vs (i + 1)) (u2 : hi ≤ cntLt ws (r + 1)) :
    hi ≤ lo + 1 :=
  match Nat.lt_or_ge (lo + 1) hi with
  | .inr h => h
  | .inl h => by
    have a1 : lo + 1 < cntLt vs (i + 1) := Nat.lt_of_lt_of_le h u1
    have a0 : lo < cntLt vs (i + 1) := Nat.lt_trans (Nat.lt_succ_self lo) a1
    have b1 : lo + 1 < cntLt ws (r + 1) := Nat.lt_of_lt_of_le h u2
    have b0 : lo < cntLt ws (r + 1) := Nat.lt_trans (Nat.lt_succ_self lo) b1
    have e1 := val_eq i vs lo hv l1 a0
    have e2 := val_eq i vs (lo + 1) hv (Nat.le_succ_of_le l1) a1
    have e3 := val_eq r ws lo hw l2 b0
    have e4 := val_eq r ws (lo + 1) hw (Nat.le_succ_of_le l2) b1
    exact absurd ⟨e1.trans e2.symm, e3.trans e4.symm⟩ (hd lo (Nat.lt_of_lt_of_le a1 (cnt_le_len (i + 1) vs)))

end ChainBlk

#print axioms ChainBlk.cnt_le_len
#print axioms ChainBlk.val_eq
#print axioms ChainBlk.blk_le
