/-
  T330 piece 519. found/Pnp519 -- a tree has at most 2^height leaves, and 2^h as a layer sum
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the work of the
  base is bounded through the number of restrictions whose tree has height at least s).

  lv T <= 2^(ht T) (lv_le_pow). With sR H g = g 0 + ... + g (H - 1) and the indicator of
  s + 1 <= h, for every h <= H
      2^h = 1 + sum_{s < H} 2^s [s + 1 <= h]                                    (pow_layer),
  so summing over restrictions turns the sum of 2^height into the counts #{height >= s + 1}
  that the switching lemma (Pnp442.switchingP) bounds.
    * ble_le, ble_lt, pow_two_mono, lv_le_pow, sR, sR_full, sR_ext, pow_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp518
import found.Pnp340

namespace Found.Pnp519

open Found.Pnp339 (DT)
open Found.Pnp340 (ht mx le_mx_l le_mx_r)
open Found.Pnp424 (lv)
open Found.Pnp478 (bv)

theorem ble_le : forall a b : Nat, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_le a b (Nat.le_of_succ_le_succ h)

theorem ble_lt : forall a b : Nat, b < a -> Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_lt a b (Nat.lt_of_succ_lt_succ h)

theorem pow_two_mono : forall a b : Nat, a <= b -> 2 ^ a <= 2 ^ b
  | a, 0, h => by
    cases a with
    | zero => exact Nat.le_refl 1
    | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | a, b + 1, h => by
    cases Nat.lt_or_ge a (b + 1) with
    | inl hl =>
      have r := pow_two_mono a b (Nat.le_of_lt_succ hl)
      show 2 ^ a <= 2 ^ b * 2
      rw [Nat.mul_two]
      exact Nat.le_trans r (Nat.le_add_right _ _)
    | inr hg => rw [Nat.le_antisymm h hg]; exact Nat.le_refl _

/-- A tree has at most 2^height leaves. -/
theorem lv_le_pow : forall T : DT, lv T <= 2 ^ ht T
  | .leaf _ => Nat.le_refl 1
  | .node _ l t => by
    show lv l + lv t <= 2 ^ (mx (ht l) (ht t)) * 2
    rw [Nat.mul_two]
    exact Nat.add_le_add (Nat.le_trans (lv_le_pow l) (pow_two_mono _ _ (le_mx_l _ _)))
      (Nat.le_trans (lv_le_pow t) (pow_two_mono _ _ (le_mx_r _ _)))

/-- g 0 + ... + g (H - 1). -/
def sR (g : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | H + 1 => sR g H + g H

/-- Below h every layer is present. -/
theorem sR_full (h : Nat) : forall H : Nat, H <= h ->
    sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H + 1 = 2 ^ H
  | 0, _ => rfl
  | H + 1, hH => by
    have ih := sR_full h H (Nat.le_trans (Nat.le_succ H) hH)
    show sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H + 2 ^ H * bv (Nat.ble (H + 1) h) + 1 = 2 ^ H * 2
    rw [ble_le (H + 1) h hH, Nat.mul_two]
    show sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H + 2 ^ H * 1 + 1 = 2 ^ H + 2 ^ H
    rw [Nat.mul_one, Nat.add_assoc, Nat.add_comm (2 ^ H) 1, (Nat.add_assoc _ 1 (2 ^ H)).symm, ih]

/-- Above h the layers are empty. -/
theorem sR_ext (h : Nat) : forall H : Nat, h <= H ->
    sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H = sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) h
  | 0, hH => by
    cases h with
    | zero => rfl
    | succ h => exact absurd hH (Nat.not_succ_le_zero h)
  | H + 1, hH => by
    cases Nat.lt_or_ge h (H + 1) with
    | inl hl =>
      have hh : h <= H := Nat.le_of_lt_succ hl
      show sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H + 2 ^ H * bv (Nat.ble (H + 1) h) = _
      rw [ble_lt (H + 1) h (Nat.lt_succ_of_le hh)]
      show sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H + 2 ^ H * 0 = _
      rw [Nat.mul_zero, Nat.add_zero]
      exact sR_ext h H hh
    | inr hg => rw [Nat.le_antisymm hH hg]

/-- 2^h as a sum of layers. -/
theorem pow_layer (h H : Nat) (hH : h <= H) :
    2 ^ h = 1 + sR (fun s => 2 ^ s * bv (Nat.ble (s + 1) h)) H := by
  rw [sR_ext h H hH, Nat.add_comm]
  exact (sR_full h h (Nat.le_refl h)).symm

end Found.Pnp519

#print axioms Found.Pnp519.ble_le
#print axioms Found.Pnp519.ble_lt
#print axioms Found.Pnp519.pow_two_mono
#print axioms Found.Pnp519.lv_le_pow
#print axioms Found.Pnp519.sR_full
#print axioms Found.Pnp519.sR_ext
#print axioms Found.Pnp519.pow_layer
