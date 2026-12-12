/-
  hodge/MailletNeg13.lean — T41 (goal G529e2 d3): the Maillet bridge for p = 13 from the negacyclic certificate
  (primitive root g = 2, h = 6): log tables tau, e, b and one certificate row u with S u j = d [j = 0],
  d = 26 (tools/mk_mailletneg.py), all checked by rfl; MailletNeg.pairs_of_bal_neg with MailletDelta.dRow_eq.
  Lean 4 core, rfl.
-/
import hodge.MailletDelta

set_option maxHeartbeats 0

namespace MailletNeg13
open NegCyc MailletBridge

def tauL : List Nat := [0, 1, 3, 4, 2, 5]
def eL : List Int := [1, 1, 1, -1, 1, 1]
def bL : List Int := [-11, -9, -5, 3, -7, -1]
def uL : List Int := [-1, 0, -1, 1, -1, 0]
/-- j-th entry (List.getD brings propext). -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthN l n
def nthI : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthI l n
def tau (j : Nat) : Nat := nthN tauL j
def e (j : Nat) : Int := nthI eL j
def bf (j : Nat) : Int := nthI bL j
def uf (j : Nat) : Int := nthI uL j

set_option maxRecDepth 100000 in
theorem chkRange : (rng 0 (5 + 1)).all (fun j => Nat.blt (tau j) (5 + 1)) = true := rfl
set_option maxRecDepth 100000 in
theorem chkCnt : (rng 0 (5 + 1)).all (fun x => decide (isum (fun j => 1 * ReindexSum.ind tau x j) (5 + 1) = 1)) = true := rfl
set_option maxRecDepth 100000 in
theorem chkF : (rng 0 (5 + 1)).all (fun i => (rng 0 (5 + 1)).all (fun j => decide (RowTransfer.F 13 ((tau i + 1) * (tau j + 1))
    = e i * e j * RowTransfer.aT (5 + 1) bf (i + j)))) = true := rfl
set_option maxRecDepth 100000 in
theorem chkE : (rng 0 (5 + 1)).all (fun i => decide (e i * e i = 1)) = true := rfl
set_option maxRecDepth 100000 in
theorem chkU0 : decide (S (5 + 1) (RowTransfer.aT (5 + 1) bf) uf 0 = 26) = true := rfl
set_option maxRecDepth 100000 in
theorem chkU : (rng 1 5).all (fun j => decide (S (5 + 1) (RowTransfer.aT (5 + 1) bf) uf j = 0)) = true := rfl
set_option maxRecDepth 100000 in
theorem chkNeg : (rng 1 (5 + 1)).all (fun t => (rng 0 (5 + 1)).all (fun r => decide (RowTransfer.F 13 (t * (13 - (r + 1)))
    = -(RowTransfer.F 13 (t * (r + 1)))))) = true := rfl

theorem d_ne : (26 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- **Balanced ⇒ pairs for p = 13** (negacyclic certificate). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 13)
    (hb : ∀ t, 1 ≤ t → t < 1 + (5 + 1) → tsum 13 t c + tsum 13 t c = c.length * 13) :
    (rng 1 (5 + 1)).all (fun x => Nat.beq (cnt x c) (cnt (13 - x) c)) = true :=
  MailletNeg.pairs_of_bal_neg 13 5 tau e bf uf 26 d_ne
    (fun j hj => Nat.le_of_ble_eq_true (all_rng _ (5 + 1) 0 j chkRange (Nat.zero_le j) hj))
    (fun x hx => decide_eq (all_rng _ (5 + 1) 0 x chkCnt (Nat.zero_le x) hx))
    (fun i j hi hj => decide_eq (all_rng _ (5 + 1) 0 j (all_rng _ (5 + 1) 0 i chkF (Nat.zero_le i) hi)
      (Nat.zero_le j) hj))
    (fun i hi => decide_eq (all_rng _ (5 + 1) 0 i chkE (Nat.zero_le i) hi))
    (decide_eq chkU0)
    (fun j hj0 hj => decide_eq (all_rng _ 5 1 j chkU hj0 hj))
    (fun t y ht1 ht2 hy0 hyp => MailletDelta.dRow_eq (5 + 1) t y hy0 hyp (fun r hr =>
      decide_eq (all_rng _ (5 + 1) 0 r (all_rng _ (5 + 1) 1 t chkNeg ht1 ht2) (Nat.zero_le r) hr)))
    c hr hb

end MailletNeg13

#print axioms MailletNeg13.chkRange
#print axioms MailletNeg13.chkCnt
#print axioms MailletNeg13.chkF
#print axioms MailletNeg13.chkE
#print axioms MailletNeg13.chkU0
#print axioms MailletNeg13.chkU
#print axioms MailletNeg13.chkNeg
#print axioms MailletNeg13.d_ne
#print axioms MailletNeg13.pairs
