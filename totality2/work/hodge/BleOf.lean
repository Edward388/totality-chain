/-
  hodge/BleOf.lean — HODGE goal HC-T1c-e5 (exact case split of the lower case): the converse of hodge/QBle.ble_true,
  y − x ≥ 0 ⇒ bleQ x y = true, so the bracket/clamp decision c² vs |u|² can be read from an inequality.
    ble_refl    bleQ x x = true
    ble_of_nn   the statement
    ble_cases   exact split tied to the Boolean: (bleQ x y = true and y - x >= 0) or (bleQ x y = false and x - y >= 0)
  Lean 4 core plus hodge/QBle, lib/RatField. Proofs by hand.
-/
import hodge.QBle
import lib.RatField

namespace BleOf
open LibRat LibInt Open.RQ QBle LibRing

theorem ble_refl (x : Q) : bleQ x x = true := by
  unfold bleQ
  have e : x.num * Int.ofNat x.den - x.num * Int.ofNat x.den = 0 := by lib_int
  rw [e]
  all_goals rfl

/-- **An inequality gives the Boolean comparison.** -/
theorem ble_of_nn (x y : Q) (h : ratPos.nn (ratR.add y (ratR.neg x))) : bleQ x y = true := by
  cases hb : bleQ x y with
  | true => rfl
  | false =>
    have h2 : ratPos.nn (ratR.add x (ratR.neg y)) := QLe.nn_sub_of_le (ble_false hb)
    have hneg : ratPos.nn (ratR.neg (ratR.add y (ratR.neg x))) := by
      have e : ratR.neg (ratR.add y (ratR.neg x)) = ratR.add x (ratR.neg y) := by lib_ring
      rw [e]
      exact h2
    have hz : ratR.add y (ratR.neg x) = ratR.zero := rat_antisymm _ h hneg
    have hxy : y = x := by
      calc y = ratR.add (ratR.add y (ratR.neg x)) x := by lib_ring
        _ = ratR.add ratR.zero x := by rw [hz]
        _ = x := by lib_ring
    rw [hxy, ble_refl x] at hb
    exact Bool.noConfusion hb

/-- **Exact case split tied to the Boolean comparison.** The branch taken is the value of `bleQ x y`, so a later
`cases` on that Boolean selects the matching inequality (no choice, no excluded middle). -/
theorem ble_cases (x y : Q) :
    (bleQ x y = true ∧ ratPos.nn (ratR.add y (ratR.neg x))) ∨
    (bleQ x y = false ∧ ratPos.nn (ratR.add x (ratR.neg y))) := by
  cases hb : bleQ x y with
  | true => exact Or.inl ⟨rfl, QLe.nn_sub_of_le (ble_true hb)⟩
  | false => exact Or.inr ⟨rfl, QLe.nn_sub_of_le (ble_false hb)⟩

end BleOf

#print axioms BleOf.ble_refl
#print axioms BleOf.ble_of_nn
#print axioms BleOf.ble_cases
