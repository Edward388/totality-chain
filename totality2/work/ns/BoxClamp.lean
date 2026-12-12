/-
  ns/BoxClamp.lean — T37 goal NS-CN1c-5 (a rational clamp onto the box): clampQ ρ y is −ρ when y ≤ −ρ, ρ when ρ ≤ y,
  and y otherwise (exact comparison hodge/QBle.bleQ). For ρ ≥ 0 it lies in [−ρ, ρ], and it is y when y is strictly
  inside. Clamping s − λP(s) coordinatewise gives a self map of the box [−ρ, ρ]ⁿ for the Sperner step (ns/Kuhn28).
    le_of_ble, ge_of_nble   the comparison read as signs
    clampQ, clamp_box, clamp_mid, clamp_cases
  Lean 4 core plus hodge/QBle. Proofs by hand.
-/
import hodge.QBle

namespace BoxClamp
open LibRat LibRing QBle

theorem le_of_ble (x y : Q) (h : bleQ x y = true) : ratPos.nn (ratR.add y (ratR.neg x)) :=
  QLe.nn_sub_of_le (ble_true h)

theorem ge_of_nble (x y : Q) (h : bleQ x y = false) : ratPos.nn (ratR.add x (ratR.neg y)) :=
  QLe.nn_sub_of_le (ble_false h)

/-- Clamp y to [−ρ, ρ]. -/
def clampQ (ρ y : Q) : Q := cond (bleQ y (ratR.neg ρ)) (ratR.neg ρ) (cond (bleQ ρ y) ρ y)

theorem two_nn (ρ : Q) (hρ : ratPos.nn ρ) : ratPos.nn (ratR.add ρ (ratR.neg (ratR.neg ρ))) := by
  have e : ratR.add ρ (ratR.neg (ratR.neg ρ)) = ratR.add ρ ρ := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hρ hρ

theorem zero_nn' (ρ : Q) : ratPos.nn (ratR.add ρ (ratR.neg ρ)) := by
  have e : ratR.add ρ (ratR.neg ρ) = ratR.zero := by lib_ring
  rw [e]
  exact ratPos.nn_zero

/-- **The clamp lies in [−ρ, ρ].** -/
theorem clamp_box (ρ y : Q) (hρ : ratPos.nn ρ) :
    ratPos.nn (ratR.add (clampQ ρ y) (ratR.neg (ratR.neg ρ))) ∧ ratPos.nn (ratR.add ρ (ratR.neg (clampQ ρ y))) := by
  unfold clampQ
  cases h1 : bleQ y (ratR.neg ρ) with
  | true => exact ⟨zero_nn' _, two_nn ρ hρ⟩
  | false =>
    cases h2 : bleQ ρ y with
    | true =>
      exact ⟨two_nn ρ hρ, zero_nn' ρ⟩
    | false => exact ⟨ge_of_nble y (ratR.neg ρ) h1, ge_of_nble ρ y h2⟩

/-- **Strictly inside, the clamp does nothing.** -/
theorem clamp_mid (ρ y : Q) (h1 : bleQ y (ratR.neg ρ) = false) (h2 : bleQ ρ y = false) : clampQ ρ y = y := by
  unfold clampQ
  rw [h1, h2]
  rfl

/-- **Three cases of the clamp**: inside (no change), cut at −ρ (y ≤ −ρ) or cut at ρ (ρ ≤ y). -/
theorem clamp_cases (ρ y : Q) :
    (clampQ ρ y = y ∧ ratPos.nn (ratR.add y (ratR.neg (ratR.neg ρ))) ∧ ratPos.nn (ratR.add ρ (ratR.neg y))) ∨
    (clampQ ρ y = ratR.neg ρ ∧ ratPos.nn (ratR.add (ratR.neg ρ) (ratR.neg y))) ∨
    (clampQ ρ y = ρ ∧ ratPos.nn (ratR.add y (ratR.neg ρ))) := by
  cases h1 : bleQ y (ratR.neg ρ) with
  | true =>
    refine Or.inr (Or.inl ⟨?_, le_of_ble y (ratR.neg ρ) h1⟩)
    unfold clampQ
    rw [h1]
    rfl
  | false =>
    cases h2 : bleQ ρ y with
    | true =>
      refine Or.inr (Or.inr ⟨?_, le_of_ble ρ y h2⟩)
      unfold clampQ
      rw [h1, h2]
      rfl
    | false => exact Or.inl ⟨clamp_mid ρ y h1 h2, ge_of_nble y (ratR.neg ρ) h1, ge_of_nble ρ y h2⟩

end BoxClamp

#print axioms BoxClamp.le_of_ble
#print axioms BoxClamp.ge_of_nble
#print axioms BoxClamp.clampQ
#print axioms BoxClamp.two_nn
#print axioms BoxClamp.zero_nn'
#print axioms BoxClamp.clamp_box
#print axioms BoxClamp.clamp_mid
#print axioms BoxClamp.clamp_cases
