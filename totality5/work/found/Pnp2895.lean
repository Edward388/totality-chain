/-
  T330 piece 2895. found/Pnp2895 -- cell 3, step C2b-3f-5: the number of steps.
  With every word of w + 1 bits, the step counts of the pieces are exact: moving a block of m words takes
  m (8 (w+1) + 7) + 3 steps (bmvN_eq), one block pair of pairP m (24 (w+1) + 14) + 3 (blkN_eq), one pair of blocks
  in the pass m (56 (w+1) + 42) + 27 (pairN_eq); the forward loop over n pairs, the reversal loop and the whole pass
  follow (fwdN_eq, revN_eq, passN_eq). A pass over a table of N words takes at most N (36 (w+1) + 66) + 10 steps
  (passN_le), and j passes over pw2 j blocks of m + 1 words at most j (N (36 (w+1) + 66) + 12) + 1 steps with
  N = pw2 j (m + 1) (loopN_le): linear in the table size times the word width, per pass.
    * bmvN_eq, blkN_eq, pairN_eq, fwdN_eq, tblN_rb, revN_eq, passN_eq, passN_le, loopN_le.
  CIC dependence: none.
-/
import found.Pnp2894
import lib.Semi
namespace Found.Pnp2895
set_option autoImplicit false
open Found.Pnp2884 (wstep)
open Found.Pnp2885 (sumL blkN)
open Found.Pnp2886 (bmvN)
open Found.Pnp2887 (revAppL)
open Found.Pnp2888 (pairN)
open Found.Pnp2889 (passBL BlkW fwdN)
open Found.Pnp2890 (rb revN passN blk_sum blk_rev)
open Found.Pnp2892 (TblN tbl_passN succ_add')
open Found.Pnp2893 (pw2 loopN)

theorem bmvN_eq (w : Nat) : forall (m : Nat) (L : List (List Bool)), BlkW w m L -> bmvN L = m * (8 * (w + 1) + 7) + 3
  | 0, [], _ => by rw [Nat.zero_mul]; rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | m + 1, a :: L, h => by
    show (4 * a.length + 2) + 1 + (2 + (4 * a.length + 1)) + 1 + bmvN L = (m + 1) * (8 * (w + 1) + 7) + 3
    rw [h.1, bmvN_eq w m L h.2]
    lib_nat

theorem blkN_eq (w : Nat) : forall (m : Nat) (L : List (List Bool)), BlkW w m L -> blkN L = m * (24 * (w + 1) + 14) + 3
  | 0, [], _ => by rw [Nat.zero_mul]; rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | m + 1, a :: L, h => by
    show wstep a.length + blkN L = (m + 1) * (24 * (w + 1) + 14) + 3
    rw [h.1, blkN_eq w m L h.2]
    show (5 * (w + 1) + 2) + 1 + (4 * (w + 1) + 2) + (4 * (w + 1) + 1) + (3 * (w + 1) + 1) + (2 + (4 * (w + 1) + 1)) +
      (2 + (4 * (w + 1) + 1)) + 1 + (m * (24 * (w + 1) + 14) + 3) = (m + 1) * (24 * (w + 1) + 14) + 3
    lib_nat

theorem pairN_eq (w m : Nat) (A B : List (List Bool)) (ha : BlkW w m A) (hb : BlkW w m B) :
    pairN A B = m * (56 * (w + 1) + 42) + 27 := by
  have hr : BlkW w m (revAppL A []) := by
    have h := blk_rev w m 0 A [] ha True.intro
    rw [Nat.zero_add] at h
    exact h
  show 2 + 1 + 1 + 1 + bmvN A + bmvN B + 1 + 1 + 1 + 1 + blkN (revAppL A []) + 1 + 1 + bmvN A + bmvN (sumL A B) + 1 = _
  rw [bmvN_eq w m A ha, bmvN_eq w m B hb, blkN_eq w m _ hr, bmvN_eq w m (sumL A B) (blk_sum w m A B ha hb)]
  lib_nat

theorem fwdN_eq (w m : Nat) : forall (n : Nat) (bl : List (List (List Bool))), TblN w m (n + n) bl ->
    fwdN bl = n * (m * (56 * (w + 1) + 42) + 27) + 3
  | 0, [], _ => by rw [Nat.zero_mul]; rfl
  | 0, _ :: _, h => nomatch h
  | n + 1, bl, h => by
    have e : (n + 1) + (n + 1) = ((n + n) + 1) + 1 := congrArg (fun t => t + 1) (succ_add' n n)
    rw [e] at h
    match bl, h with
    | a :: b :: rest, h =>
      show pairN a b + fwdN rest = (n + 1) * (m * (56 * (w + 1) + 42) + 27) + 3
      rw [pairN_eq w m a b h.1 h.2.1, fwdN_eq w m n rest h.2.2]
      lib_nat

theorem tblN_rb (w m : Nat) : forall (a b : Nat) (cs ds : List (List (List Bool))), TblN w m a cs -> TblN w m b ds ->
    TblN w m (b + a) (rb cs ds)
  | 0, _, [], _, _, hd => hd
  | 0, _, _ :: _, _, h, _ => nomatch h
  | _ + 1, _, [], _, h, _ => nomatch h
  | a + 1, b, c :: cs, ds, hc, hd => by
    have e : b + (a + 1) = (b + 1) + a := (succ_add' b a).symm
    rw [e]
    have hr : BlkW w m (revAppL c []) := by
      have h := blk_rev w m 0 c [] hc.1 True.intro
      rw [Nat.zero_add] at h
      exact h
    exact tblN_rb w m a (b + 1) cs (revAppL c [] :: ds) hc.2 (And.intro hr hd)

theorem revN_eq (w m : Nat) : forall (n : Nat) (ds : List (List (List Bool))), TblN w m n ds ->
    revN ds = n * (m * (8 * (w + 1) + 7) + 9) + 3
  | 0, [], _ => by rw [Nat.zero_mul]; rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | n + 1, d :: ds, h => by
    show 2 + 1 + 1 + 1 + bmvN d + 1 + revN ds = (n + 1) * (m * (8 * (w + 1) + 7) + 9) + 3
    rw [bmvN_eq w m d h.1, revN_eq w m n ds h.2]
    lib_nat

theorem passN_eq (w m n : Nat) (bl : List (List (List Bool))) (h : TblN w m (n + n) bl) :
    passN bl = (n * (m * (56 * (w + 1) + 42) + 27) + 3) + (n * ((m + m) * (8 * (w + 1) + 7) + 9) + 3) + 4 := by
  have hr : TblN w (m + m) n (rb (passBL bl) []) := by
    have h2 := tblN_rb w (m + m) n 0 (passBL bl) [] (tbl_passN w m n bl h) True.intro
    rw [Nat.zero_add] at h2
    exact h2
  show 1 + 1 + fwdN bl + 1 + 1 + revN (rb (passBL bl) []) = _
  rw [fwdN_eq w m n bl h, revN_eq w (m + m) n _ hr]
  lib_nat

/-- **A pass over N words takes at most N (36 (w+1) + 66) + 10 steps.** -/
theorem passN_le (w m n : Nat) (bl : List (List (List Bool))) (h : TblN w (m + 1) (n + n) bl) :
    passN bl <= (n + n) * (m + 1) * (36 * (w + 1) + 66) + 10 := by
  rw [passN_eq w (m + 1) n bl h]
  have e : (n + n) * (m + 1) * (36 * (w + 1) + 66) + 10 =
      ((n * ((m + 1) * (56 * (w + 1) + 42) + 27) + 3) + (n * (((m + 1) + (m + 1)) * (8 * (w + 1) + 7) + 9) + 3) + 4) +
      (76 * n * m + 40 * n) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem loop_ar (j P m W : Nat) : (j + 1) * ((P + P) * (m + 1) * W + 12) + 1 =
    1 + ((P + P) * (m + 1) * W + 10) + 1 + (j * (P * (m + 1 + m + 1) * W + 12) + 1) := by
  lib_nat

/-- **j passes: linear in the table size times the word width, per pass.** -/
theorem loopN_le (w : Nat) : forall (j m : Nat) (bl : List (List (List Bool))), TblN w (m + 1) (pw2 j) bl ->
    loopN j bl <= j * (pw2 j * (m + 1) * (36 * (w + 1) + 66) + 12) + 1
  | 0, _, _, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 1
  | j + 1, m, bl, h => by
    show 1 + passN bl + 1 + loopN j (passBL bl) <=
      (j + 1) * ((pw2 j + pw2 j) * (m + 1) * (36 * (w + 1) + 66) + 12) + 1
    have h1 := passN_le w m (pw2 j) bl h
    have h2 := loopN_le w j (m + 1 + m) (passBL bl) (tbl_passN w (m + 1) (pw2 j) bl h)
    rw [loop_ar j (pw2 j) m (36 * (w + 1) + 66)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h1 1) 1) h2

end Found.Pnp2895

#print axioms Found.Pnp2895.bmvN_eq
#print axioms Found.Pnp2895.blkN_eq
#print axioms Found.Pnp2895.pairN_eq
#print axioms Found.Pnp2895.fwdN_eq
#print axioms Found.Pnp2895.tblN_rb
#print axioms Found.Pnp2895.revN_eq
#print axioms Found.Pnp2895.passN_eq
#print axioms Found.Pnp2895.passN_le
#print axioms Found.Pnp2895.loop_ar
#print axioms Found.Pnp2895.loopN_le
