/-
  hodge/QBle.lean — HODGE goal HC-T1c-e2 (onto, lower half): a Boolean comparison of the chain's rationals for the
  bisection test of hodge/Bisect. bleQ x y looks at the sign of y.num·x.den − x.num·y.den:
    ble_true    bleQ x y = true  ⇒ leQ x y
    ble_false   bleQ x y = false ⇒ leQ y x
  Lean 4 core plus hodge/QLe, lib/IntRing. Proofs by hand.
-/
import hodge.QLe
import lib.IntRing

namespace QBle
open LibRat LibInt Open.RQ

def bleQ (x y : Q) : Bool :=
  match y.num * Int.ofNat x.den - x.num * Int.ofNat y.den with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem ble_true {x y : Q} (h : bleQ x y = true) : leQ x y := by
  unfold bleQ at h
  revert h
  cases e : y.num * Int.ofNat x.den - x.num * Int.ofNat y.den with
  | ofNat n =>
    intro _
    show Int.NonNeg (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den)
    rw [e]
    exact Int.NonNeg.mk n
  | negSucc n =>
    intro h
    exact Bool.noConfusion h

theorem neg_sub' (a b : Int) : a - b = -(b - a) := by lib_int

theorem ble_false {x y : Q} (h : bleQ x y = false) : leQ y x := by
  unfold bleQ at h
  revert h
  cases e : y.num * Int.ofNat x.den - x.num * Int.ofNat y.den with
  | ofNat n =>
    intro h
    exact Bool.noConfusion h
  | negSucc n =>
    intro _
    show Int.NonNeg (x.num * Int.ofNat y.den - y.num * Int.ofNat x.den)
    rw [neg_sub', e]
    exact Int.NonNeg.mk (n + 1)

end QBle

#print axioms QBle.ble_true
#print axioms QBle.neg_sub'
#print axioms QBle.ble_false
