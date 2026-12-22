/-
  lib/acc/AccFieldCost33.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F33: the per-level cost
  CA of the counted fold (AccSatCostB9) in closed form, the last growth factor of the FC bound (AccFieldCost32).
  Each level adds at most X³·(3·WA + 7) with X = TA + 1 ≤ cb j (a + 1) (AccFieldCost30), so
      CA j a W ≤ j · (cb j (a + 1))³ · (3·(3^j·W) + 7)                                        (ca_le)
    cb_pos, cb_step, cb_mono, pw3_mono, ca_step, kk, kk_mono, ca_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost32

namespace LibAccFieldCost33
open LibAccSatCostB9 LibAccFieldCost30 LibAccFieldCost23

theorem cb_pos {x : Nat} (hx : 1 ≤ x) : ∀ j, 1 ≤ cb j x
  | 0 => hx
  | j + 1 => by
    show 1 ≤ cb j x * cb j x * cb j x
    exact Nat.mul_le_mul (Nat.mul_le_mul (cb_pos hx j) (cb_pos hx j)) (cb_pos hx j)

theorem cb_step {x : Nat} (hx : 1 ≤ x) (j : Nat) : cb j x ≤ cb (j + 1) x := by
  show cb j x ≤ cb j x * cb j x * cb j x
  have h := cb_pos hx j
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.le_trans (Nat.mul_le_mul_left _ h)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h)))

theorem cb_mono {x : Nat} (hx : 1 ≤ x) {i j : Nat} (h : i ≤ j) : cb i x ≤ cb j x := by
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    subst hc
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih => exact Nat.le_trans (ih (Nat.le_add_right i c)) (cb_step hx (i + c))

theorem pw3_mono : ∀ {i j : Nat}, i ≤ j → 3 ^ i ≤ 3 ^ j := by
  intro i j h
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    subst hc
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih =>
      exact Nat.le_trans (ih (Nat.le_add_right i c))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by decide : 1 ≤ 3)))

/-- one level of CA is at most X³·(3·WA + 7) with X = TA + 1. -/
theorem ca_step (T Wd : Nat) :
    T * T * (Wd + 2) + T * T * T * (Wd + Wd + 2) + (2 * (T * T) + T * T * T) ≤
      (T + 1) * (T + 1) * (T + 1) * (3 * Wd + 7) := by
  have e : (T + 1) * (T + 1) * (T + 1) * (3 * Wd + 7) =
      T * T * (Wd + 2) + T * T * T * (Wd + Wd + 2) + (2 * (T * T) + T * T * T) +
      (T * T * T * (Wd + 4) + T * T * (8 * Wd + 17) + T * (9 * Wd + 21) + (3 * Wd + 7)) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

/-- the level-j factor. -/
def kk (a W j : Nat) : Nat := cb j (a + 1) * cb j (a + 1) * cb j (a + 1) * (3 * (3 ^ j * W) + 7)

theorem kk_mono (a W : Nat) {i j : Nat} (h : i ≤ j) : kk a W i ≤ kk a W j := by
  have h1 := cb_mono (Nat.le_add_left 1 a) h
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (pw3_mono h))) 7)

/-- **The per-level cost in closed form.** -/
theorem ca_le (a W : Nat) : ∀ j, CA j a W ≤ j * kk a W j
  | 0 => Nat.zero_le _
  | j + 1 => by
    show CA j a W + (TA j a * TA j a * (WA j W + 2) + TA j a * TA j a * TA j a * (WA j W + WA j W + 2) +
      (2 * (TA j a * TA j a) + TA j a * TA j a * TA j a)) ≤ (j + 1) * kk a W (j + 1)
    have ih := Nat.le_trans (ca_le a W j) (Nat.mul_le_mul_left j (kk_mono a W (Nat.le_succ j)))
    have hX := ta_le a j
    have hs : TA j a * TA j a * (WA j W + 2) + TA j a * TA j a * TA j a * (WA j W + WA j W + 2) +
        (2 * (TA j a * TA j a) + TA j a * TA j a * TA j a) ≤ kk a W (j + 1) := by
      refine Nat.le_trans (ca_step (TA j a) (WA j W)) (Nat.le_trans ?_ (kk_mono a W (Nat.le_succ j)))
      rw [wa_eq W j]
      exact Nat.mul_le_mul_right _ (mul3_le hX)
    have e : (j + 1) * kk a W (j + 1) = j * kk a W (j + 1) + kk a W (j + 1) := by
      generalize kk a W (j + 1) = x; lib_nat
    rw [e]
    exact Nat.add_le_add ih hs

end LibAccFieldCost33

#print axioms LibAccFieldCost33.cb_pos
#print axioms LibAccFieldCost33.cb_step
#print axioms LibAccFieldCost33.cb_mono
#print axioms LibAccFieldCost33.pw3_mono
#print axioms LibAccFieldCost33.ca_step
#print axioms LibAccFieldCost33.kk_mono
#print axioms LibAccFieldCost33.ca_le
