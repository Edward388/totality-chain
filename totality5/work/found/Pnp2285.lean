/-
  T330 piece 2285. found/Pnp2285 (written by window 4 for window 5, request R2 of 2026-12-20 08:36 PST) -- choosing the field size.
  gen_c: one size condition of Pnp2267.orc_half, 2 (a |E|^(2p) |E|^M + |E|^(2p) L T B |E|) <= |E| nb els p M,
  follows from 4 a <= |E| and 4 L T B <= |E|^M. pow2_up: every X >= 1 has an f with X <= 2^f <= 2 X (induction
  on X, no logarithm function). r2_param: with X = 4 (a1 + a2 + a3) + 40 (D + 1) (a_i the polynomial factors of
  c1-c3 in n = LT + LW + LK, k, d, LU) there is an f with 2^f <= 2 X such that every list els of length 2^f (for
  example the field ffD 1 f) and every B with 4 (2 + L2 + L3) |ts| B <= |E|^n satisfy c1, c2, c3 of orc_half
  (with T = ts.length, L2 and L3 the lengths of the two famL lists) and h1 of low_dich (40 (D + 1) <= |E|).
  So the field has at most 2 X elements, a polynomial in n, k, d, LU, D, and f <= log2 (2 X).
    * gen_c, pow2_up, r2_param.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2267

namespace Found.Pnp2285

set_option autoImplicit false

open Found.Pnp2257 (nb)

variable {R : Type}

/-- One size condition of orc_half from two simple bounds. -/
theorem gen_c (els : List R) (p M a L T B : Nat) (h4a : 4 * a <= els.length) (hB : 4 * (L * (T * B)) <= els.length ^ M) :
    2 * (a * (els.length ^ p * els.length ^ p) * els.length ^ M + els.length ^ p * (els.length ^ p * (L * (T * B))) * els.length)
      <= els.length * nb els p M := by
  show _ <= els.length * (els.length ^ p * (els.length ^ p * els.length ^ M))
  generalize L * (T * B) = Y at hB
  generalize els.length ^ p = P
  generalize els.length ^ M = Q at hB
  generalize els.length = E at h4a hB
  have s1 : (4 * a) * (P * P * Q) <= E * (P * P * Q) := Nat.mul_le_mul h4a (Nat.le_refl _)
  have s2 : (4 * Y) * (P * P * E) <= Q * (P * P * E) := Nat.mul_le_mul hB (Nat.le_refl _)
  have s := Nat.add_le_add s1 s2
  have e1 : (4 * a) * (P * P * Q) + (4 * Y) * (P * P * E) = (2 * (a * (P * P) * Q + P * (P * Y) * E)) * 2 := by lib_nat
  have e2 : E * (P * P * Q) + Q * (P * P * E) = (E * (P * (P * Q))) * 2 := by lib_nat
  rw [e1, e2] at s
  exact Found.Pnp101.cancel_r (by decide : 1 <= 2) s

/-- Every X >= 1 lies between 2^f and its half. -/
theorem pow2_up : forall X : Nat, 1 <= X -> exists f : Nat, X <= 2 ^ f /\ 2 ^ f <= 2 * X
  | 0, h => absurd h (by decide)
  | 1, _ => ⟨0, Nat.le_refl 1, by decide⟩
  | X + 2, _ =>
    match pow2_up (X + 1) (Nat.succ_le_succ (Nat.zero_le X)) with
    | ⟨f, h1, h2⟩ =>
      have hm : 2 * (X + 1) <= 2 * (X + 2) := Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_succ (X + 1))
      match Nat.lt_or_ge (2 ^ f) (X + 2) with
      | Or.inr hge => ⟨f, hge, Nat.le_trans h2 hm⟩
      | Or.inl hlt =>
        have heq : 2 ^ f = X + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) h1
        have e : 2 ^ (f + 1) = (X + 1) + (X + 1) := by
          show 2 ^ f * 2 = _
          rw [heq]; lib_nat
        ⟨f + 1, by rw [e]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le X)) (X + 1),
          by rw [e]; exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) hm⟩

/-- **R2.** A field size 2^f <= 2 X that meets c1-c3 of orc_half and h1 of low_dich. -/
theorem r2_param (LT LW LK LU k d D T L2 L3 : Nat) :
    exists f : Nat, 2 ^ f <= 2 * (4 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) + (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) + (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU))) + 40 * (D + 1)) /\
      forall (els : List R), els.length = 2 ^ f -> forall B : Nat,
        4 * ((2 + (L2 + L3)) * (T * B)) <= els.length ^ (LT + (LW + LK)) ->
        (2 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK)) * (els.length ^ (LT + (LW + LK)) * (2 * (T * B))) * els.length) <= els.length * nb els (LT + (LW + LK)) (LT + (LW + LK))) /\ (2 * (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK) + (k + (k + k))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * (L2 * (T * B))) * els.length) <= els.length * nb els (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK))) /\ (2 * ((LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) * els.length ^ (LT + (LW + LK)) + els.length ^ LU * (els.length ^ LU * (L3 * (T * B))) * els.length) <= els.length * nb els LU (LT + (LW + LK))) /\ 40 * (D + 1) <= els.length := by
  have hX : 1 <= (4 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) + (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) + (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU))) + 40 * (D + 1)) :=
    Nat.le_trans (by decide : 1 <= 40 * (0 + 1)) (Nat.le_trans
      (Nat.mul_le_mul (Nat.le_refl 40) (Nat.succ_le_succ (Nat.zero_le D))) (Nat.le_add_left _ _))
  match pow2_up _ hX with
  | ⟨f, h1, h2⟩ =>
    refine ⟨f, h2, fun els hl B hB => ?_⟩
    have hE : (4 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) + (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) + (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU))) + 40 * (D + 1)) <= els.length := by rw [hl]; exact h1
    have hA : 4 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) + (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) + (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU))) <= els.length := Nat.le_trans (Nat.le_add_right _ _) hE
    have hA1 : 4 * ((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) <= els.length :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.le_add_right _ _)) hA
    have hA2 : 4 * ((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) <= els.length :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))) hA
    have hA3 : 4 * (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) <= els.length :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))) hA
    have hL1 : 4 * (2 * (T * B)) <= els.length ^ (LT + (LW + LK)) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_le_mul (Nat.le_add_right 2 _) (Nat.le_refl _))) hB
    have hL2 : 4 * (L2 * (T * B)) <= els.length ^ (LT + (LW + LK)) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_le_mul
        (Nat.le_trans (Nat.le_add_right L2 L3) (Nat.le_add_left _ 2)) (Nat.le_refl _))) hB
    have hL3 : 4 * (L3 * (T * B)) <= els.length ^ (LT + (LW + LK)) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_le_mul
        (Nat.le_trans (Nat.le_add_left L3 L2) (Nat.le_add_left _ 2)) (Nat.le_refl _))) hB
    exact ⟨gen_c els _ _ _ _ _ _ hA1 hL1, gen_c els _ _ _ _ _ _ hA2 hL2, gen_c els _ _ _ _ _ _ hA3 hL3,
      Nat.le_trans (Nat.le_add_left _ _) hE⟩

end Found.Pnp2285

#print axioms Found.Pnp2285.gen_c
#print axioms Found.Pnp2285.pow2_up
#print axioms Found.Pnp2285.r2_param
