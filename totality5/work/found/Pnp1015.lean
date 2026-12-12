/-
  T330 piece 1015. found/Pnp1015 -- comparing two binary strings of the same length (route (a)-3,
  toward V0c in P_RM: Kannan's test compares idxB q < idxB p for strings of length pow2 m, whose
  values are far too large for unary; for strings of the same length the comparison is decided at
  the first differing bit, which a loop with a three-valued state finds).

  fab a b: 1 when a < b, 2 when a > b, 0 when equal. nxt s a b: the state after one bit. lexS s q p:
  the state after all bits of q. lexS_pos: a decided state stays. lex_val: for |q| = |p|,
  lexS 0 q p is 1 exactly when idxB q < idxB p (blt_add: a common top part does not change the
  comparison).
    * fab, nxt, lexS; fab_le, nxt_le, lexS_pos, dp1_cons, lt_top, ble_add, blt_add, lex_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1013
import lib.Semi

namespace Found.Pnp1015

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp775 (idxB idx_lt)
open Found.Pnp935 (hdB)

def fab (a b : Bool) : Nat := bitv (!a && b) + bitv (a && !b) + bitv (a && !b)

def nxt : Nat -> Bool -> Bool -> Nat
  | 0, a, b => fab a b
  | k + 1, _, _ => k + 1

def lexS : Nat -> List Bool -> List Bool -> Nat
  | s, [], _ => s
  | s, a :: q, p => lexS (nxt s a (hdB p)) q (dp 1 p)

theorem fab_le (a b : Bool) : fab a b <= 2 := by
  cases a with
  | false => cases b with
    | false => exact Nat.zero_le 2
    | true => exact Nat.le_succ 1
  | true => cases b with
    | false => exact Nat.le_refl 2
    | true => exact Nat.zero_le 2

theorem nxt_le (s : Nat) (a b : Bool) (h : s <= 2) : nxt s a b <= 2 := by
  cases s with
  | zero => exact fab_le a b
  | succ k => exact h

theorem lexS_pos : forall (q p : List Bool) (k : Nat), lexS (k + 1) q p = k + 1
  | [], _, _ => rfl
  | _ :: q, p, k => lexS_pos q (dp 1 p) k

theorem dp1_cons (b : Bool) (p : List Bool) : dp 1 (b :: p) = p := by
  cases p with
  | nil => rfl
  | cons _ _ => rfl

theorem lt_top (A B n : Nat) (hA : A < pow2 n) : A < pow2 n + B :=
  Nat.lt_of_lt_of_le hA (Nat.le_add_right _ _)

theorem ble_add (a b : Nat) : forall P : Nat, Nat.ble (P + a) (P + b) = Nat.ble a b
  | 0 => by rw [Nat.zero_add, Nat.zero_add]
  | P + 1 => by
    rw [Nat.succ_add, Nat.succ_add]
    exact ble_add a b P

theorem blt_add (P a b : Nat) : Nat.blt (P + a) (P + b) = Nat.blt a b := by
  show Nat.ble (P + a + 1) (P + b) = Nat.ble (a + 1) b
  rw [Nat.add_assoc]
  exact ble_add (a + 1) b P

theorem lex_val : forall (q p : List Bool), q.length = p.length ->
    Nat.beq (lexS 0 q p) 1 = Nat.blt (idxB q) (idxB p)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: q, b :: p, h => by
    have hl : q.length = p.length := Nat.succ.inj h
    show Nat.beq (lexS (fab a b) q (dp 1 (b :: p))) 1 = Nat.blt (idxB (a :: q)) (idxB (b :: p))
    rw [dp1_cons]
    cases a with
    | false => cases b with
      | false => exact lex_val q p hl
      | true =>
        show Nat.beq (lexS 1 q p) 1 = Nat.blt (idxB q) (pow2 p.length + idxB p)
        rw [lexS_pos q p 0]
        exact (Found.Pnp185.blt_of_lt _ _ (lt_top _ _ _ (by rw [← hl]; exact idx_lt q))).symm
    | true => cases b with
      | false =>
        show Nat.beq (lexS 2 q p) 1 = Nat.blt (pow2 q.length + idxB q) (idxB p)
        rw [lexS_pos q p 1]
        have hp : idxB p < pow2 q.length + idxB q := by rw [hl]; exact lt_top _ _ _ (idx_lt p)
        exact (Found.Pnp111.ble_false_of_lt (Nat.lt_succ_of_lt hp)).symm
      | true =>
        show Nat.beq (lexS 0 q p) 1 = Nat.blt (pow2 q.length + idxB q) (pow2 p.length + idxB p)
        rw [lex_val q p hl, hl]
        exact (blt_add (pow2 p.length) (idxB q) (idxB p)).symm

end Found.Pnp1015

#print axioms Found.Pnp1015.fab_le
#print axioms Found.Pnp1015.nxt_le
#print axioms Found.Pnp1015.lexS_pos
#print axioms Found.Pnp1015.dp1_cons
#print axioms Found.Pnp1015.lt_top
#print axioms Found.Pnp1015.ble_add
#print axioms Found.Pnp1015.blt_add
#print axioms Found.Pnp1015.lex_val
