/-
  ns/Kuhn28.lean — T37 goal NS-CN1c-5 (the sign test from the displacement): ns/Kuhn27.small_disp with the sign test
  read off the rational displacement itself, neg v q = not (0 ≤ D v q) by the exact comparison hodge/QBle.bleQ.
  The bottom-face condition becomes 0 ≤ D v q there (as a Boolean comparison).
    nn_of, nn_neg_of    the comparison read as signs
    small_disp_q        the statement
  Lean 4 core plus ns/Kuhn27, hodge/QBle. Proofs by hand.
-/
import ns.Kuhn27
import hodge.QBle

namespace Kuhn28
open Kuhn3 Kuhn10 Kuhn27 LibRat LibRing QBle

theorem nn_neg_of (y : Q) (h : bleQ zeroQ y = false) : ratPos.nn (ratR.neg y) := by
  have h1 : ratPos.nn (ratR.add ratR.zero (ratR.neg y)) := QLe.nn_sub_of_le (ble_false h)
  have e : ratR.add ratR.zero (ratR.neg y) = ratR.neg y := by lib_ring
  rw [e] at h1
  exact h1

theorem nn_of (y : Q) (h : bleQ zeroQ y = true) : ratPos.nn y := by
  have h1 : ratPos.nn (ratR.add y (ratR.neg ratR.zero)) := QLe.nn_sub_of_le (ble_true h)
  have e : ratR.add y (ratR.neg ratR.zero) = y := by lib_ring
  rw [e] at h1
  exact h1

/-- **A vertex of small nonnegative displacement**, sign test by exact comparison. -/
theorem small_disp_q (dec : DecidableEq Cfg) (c m : Nat) (D : List Nat → Nat → Q) (L : Q)
    (hbot : ∀ v q, atN v q = 0 → bleQ zeroQ (D v q) = true)
    (htop : ∀ v q, atN v q = c + 1 → ratPos.nn (ratR.neg (D v q)))
    (hlip : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (ratR.add (ratR.add L (D v q)) (ratR.neg (D w q)))) :
    ∃ w : List Nat, w.length = m ∧ (∀ q, q < m → atN w q ≤ c + 1) ∧ ∀ q, q < m →
      ratPos.nn (D w q) ∧ ratPos.nn (ratR.add L (ratR.neg (D w q))) := by
  refine small_disp dec c m D L (fun v q => !(bleQ zeroQ (D v q))) ?_ ?_ ?_ htop hlip
  · intro v q h
    cases hb : bleQ zeroQ (D v q) with
    | false => exact nn_neg_of (D v q) hb
    | true =>
      have h' : (!(bleQ zeroQ (D v q))) = true := h
      rw [hb] at h'
      exact Bool.noConfusion h'
  · intro v q h
    cases hb : bleQ zeroQ (D v q) with
    | true => exact nn_of (D v q) hb
    | false =>
      have h' : (!(bleQ zeroQ (D v q))) = false := h
      rw [hb] at h'
      exact Bool.noConfusion h'
  · intro v q h
    show (!(bleQ zeroQ (D v q))) = false
    rw [hbot v q h]
    rfl

end Kuhn28

#print axioms Kuhn28.nn_neg_of
#print axioms Kuhn28.nn_of
#print axioms Kuhn28.small_disp_q
