/-
  T330 piece 2710. found/Pnp2710 -- H67 path (i), piece K6f-14: the round's choice depends only on the count, and the
  size of the selection.
  The round of Pnp2688 picks amin (ctrC ...) over the candidates, where ctrC is pow2 (count) * pow2 c (Pnp2685).
  Since pow2 is strictly increasing and pow2 c > 0, comparing pow2 a * P with pow2 b * P is comparing a with b
  (ble_scale), so aminA and amin of the scaled value equal those of the count itself (aminA_scale, amin_scale).
  The selection circuit of Pnp2709 costs at most |ys| (3 M + 1 + 4 (M + 1) + 4 k) when all count and bit formulas
  are single wires or constants (sel_size).
    * pow2_pos2, pow2_lt2, mul_lt_pos, ble_scale, aminA_scale, amin_scale, gates_cntW, gates_bitW, sel_size.
  CIC dependence: none.
-/
import found.Pnp2709
namespace Found.Pnp2710
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2709 (sel cntW bitW)

theorem pow2_pos2 : forall n, 0 < pow2 n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.lt_of_lt_of_le (pow2_pos2 n) (Nat.le_add_right (pow2 n) (pow2 n))

theorem pow2_lt2 (a : Nat) : forall b, a < b -> pow2 a < pow2 b
  | 0, h => absurd h (Nat.not_lt_zero a)
  | b + 1, h => by
    show pow2 a < pow2 b + pow2 b
    cases Nat.lt_or_ge a b with
    | inl hl => exact Nat.lt_of_lt_of_le (pow2_lt2 a b hl) (Nat.le_add_right _ _)
    | inr hg =>
      have e : a = b := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact Nat.lt_add_of_pos_right (pow2_pos2 b)

theorem mul_lt_pos (u v P : Nat) (h : u < v) (hP : 0 < P) : u * P < v * P := by
  have h1 : (u + 1) * P ≤ v * P := Nat.mul_le_mul_right P h
  cases P with
  | zero => exact absurd hP (Nat.lt_irrefl 0)
  | succ Q =>
    have e : (u + 1) * (Q + 1) = u * (Q + 1) + Q + 1 := by lib_nat
    rw [e] at h1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right (u * (Q + 1)) Q)) h1

theorem ble_scale (a b P : Nat) (hP : 0 < P) : Nat.ble (pow2 a * P) (pow2 b * P) = Nat.ble a b := by
  cases e : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true e
    cases Nat.lt_or_ge a b with
    | inl hl => exact Nat.ble_eq_true_of_le (Nat.le_of_lt (mul_lt_pos _ _ P (pow2_lt2 a b hl) hP))
    | inr hg =>
      rw [Nat.le_antisymm hab hg]
      exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  | false =>
    cases e2 : Nat.ble (pow2 a * P) (pow2 b * P) with
    | false => rfl
    | true =>
      have hba : b < a := by
        cases Nat.lt_or_ge b a with
        | inl h => exact h
        | inr h => rw [Nat.ble_eq_true_of_le h] at e; exact Bool.noConfusion e
      have h1 := mul_lt_pos _ _ P (pow2_lt2 b a hba) hP
      exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_le_of_gt h1)

theorem aminA_scale {X : Type} (f : X -> Nat) (P : Nat) (hP : 0 < P) :
    forall (ys : List X) (b : X), aminA (fun y => pow2 (f y) * P) b ys = aminA f b ys
  | [], _ => rfl
  | y :: ys, b => by
    show aminA (fun y => pow2 (f y) * P) (cond (Nat.ble (pow2 (f b) * P) (pow2 (f y) * P)) b y) ys =
      aminA f (cond (Nat.ble (f b) (f y)) b y) ys
    rw [ble_scale (f b) (f y) P hP]
    exact aminA_scale f P hP ys _

theorem amin_scale {X : Type} (f : X -> Nat) (P : Nat) (hP : 0 < P) (y0 : X) :
    forall ys : List X, amin (fun y => pow2 (f y) * P) y0 ys = amin f y0 ys
  | [] => rfl
  | y :: ys => aminA_scale f P hP ys y

theorem gates_cntW (M K j : Nat) : gatesV (cntW M K j) = 0 := by
  unfold cntW
  cases Nat.blt j (M + 1) <;> rfl

theorem gates_bitW (M k K i : Nat) : gatesV (bitW M k K i) = 0 := by
  unfold bitW
  cases Nat.blt i k <;> rfl

/-- **The size of the selection circuit.** -/
theorem sel_size {X : Type} (M k : Nat) (UY : X -> Nat -> V) (YB : X -> Nat -> Bool)
    (hU : forall y j, gatesV (UY y j) = 0) :
    forall (ys : List X) (K : Nat) (ub pb : Nat -> V), (forall j, gatesV (ub j) = 0) -> (forall i, gatesV (pb i) = 0) ->
      sizeC (sel M k UY YB K ub pb ys).1 ≤ ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * k))
  | [], _, _, _, _, _ => Nat.zero_le _
  | y :: ys, K, ub, pb, hb, hp => by
    show sizeC (Found.Pnp2708.stepC K M k ub (UY y) pb (YB y) ++ (sel M k UY YB (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).1) ≤ _
    rw [Found.Pnp2693.size_app]
    have h1 := Found.Pnp2708.size_step K M k ub (UY y) pb (YB y) hb (hU y) hp
    have h2 := sel_size M k UY YB hU ys (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) (gates_cntW M K) (gates_bitW M k K)
    have e : (ys.length + 1) * (3 * M + 1 + (4 * (M + 1) + 4 * k)) =
        (3 * M + 1 + (4 * (M + 1) + 4 * k)) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * k)) := by
      generalize 3 * M + 1 + (4 * (M + 1) + 4 * k) = Z
      lib_nat
    show _ ≤ (ys.length + 1) * _
    rw [e]
    exact Nat.add_le_add h1 h2

end Found.Pnp2710

#print axioms Found.Pnp2710.pow2_pos2
#print axioms Found.Pnp2710.pow2_lt2
#print axioms Found.Pnp2710.mul_lt_pos
#print axioms Found.Pnp2710.ble_scale
#print axioms Found.Pnp2710.aminA_scale
#print axioms Found.Pnp2710.amin_scale
#print axioms Found.Pnp2710.gates_cntW
#print axioms Found.Pnp2710.gates_bitW
#print axioms Found.Pnp2710.sel_size
