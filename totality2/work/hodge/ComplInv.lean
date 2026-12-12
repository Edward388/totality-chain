/-
  hodge/ComplInv.lean — T41 cycle 1436 (goal G826 — done): complex conjugation is an involution on Hodge-type data.
  For m = m' + 1:
    sub_sub      x ≤ m ⇒ m − (m − x) = x
    compl_inR    entries in (0, m) stay in (0, m) under x ↦ m − x
    compl_compl  m − (m − c) = c for entries in (0, m)
    compl_hodge  c in (0, m) and balanced ⇒ m − c in (0, m) and balanced
  so conjugation permutes the Hodge characters of degree m and is its own inverse.

  Lean 4 core plus hodge/ComplBal, hodge/GcdHand (sub_add'), hodge/ModHand (add_sub').
-/
import hodge.ComplBal

namespace ComplInv
open Indecomp PairsSplit

theorem sub_sub (m x : Nat) (h : x ≤ m) : m - (m - x) = x := by
  have e := GcdHand.sub_add' x m h
  generalize m - x = y at e ⊢
  rw [← e, Nat.add_comm y x, ModHand.add_sub']

theorem compl_inR (m' : Nat) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    (c.map (fun x => m' + 1 - x)).all (inR (m' + 1)) = true
  | [], _ => rfl
  | x :: c, hr => by
    have hr' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := hr
    have hx0 : 0 < x := Nat.le_of_ble_eq_true (andL (andL hr'))
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    have e := GcdHand.sub_add' x (m' + 1) (Nat.le_of_lt hxm)
    have p0 : 0 < m' + 1 - x := by
      cases ey : m' + 1 - x with
      | succ k => exact Nat.succ_pos k
      | zero =>
        rw [ey, Nat.zero_add] at e
        rw [e] at hxm
        exact absurd hxm (Nat.lt_irrefl _)
    have pl : m' + 1 - x < m' + 1 := by
      have l := Nat.add_lt_add_left hx0 (m' + 1 - x)
      rw [Nat.add_zero, e] at l
      exact l
    show (inR (m' + 1) (m' + 1 - x) && (c.map (fun x => m' + 1 - x)).all (inR (m' + 1))) = true
    rw [compl_inR m' c (andR hr')]
    show ((Nat.blt 0 (m' + 1 - x) && Nat.blt (m' + 1 - x) (m' + 1)) && true) = true
    have e1 : Nat.blt 0 (m' + 1 - x) = true := Nat.ble_eq_true_of_le p0
    have e2 : Nat.blt (m' + 1 - x) (m' + 1) = true := Nat.ble_eq_true_of_le pl
    rw [e1, e2]
    rfl

theorem compl_compl (m' : Nat) : ∀ c : List Nat, c.all (inR (m' + 1)) = true →
    (c.map (fun x => m' + 1 - x)).map (fun x => m' + 1 - x) = c
  | [], _ => rfl
  | x :: c, hr => by
    have hr' : (inR (m' + 1) x && c.all (inR (m' + 1))) = true := hr
    have hxm : x < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hr'))
    show (m' + 1 - (m' + 1 - x)) :: (c.map (fun x => m' + 1 - x)).map (fun x => m' + 1 - x) = x :: c
    rw [sub_sub _ _ (Nat.le_of_lt hxm), compl_compl m' c (andR hr')]

theorem compl_hodge (m' : Nat) (c : List Nat) (hr : c.all (inR (m' + 1)) = true) (hb : bal (m' + 1) c = true) :
    (c.map (fun x => m' + 1 - x)).all (inR (m' + 1)) = true ∧ bal (m' + 1) (c.map (fun x => m' + 1 - x)) = true :=
  ⟨compl_inR m' c hr, ComplBal.compl_bal m' c hr hb⟩

end ComplInv

#print axioms ComplInv.sub_sub
#print axioms ComplInv.compl_inR
#print axioms ComplInv.compl_compl
#print axioms ComplInv.compl_hodge
