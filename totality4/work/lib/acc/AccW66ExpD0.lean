/-
  lib/acc/AccW66ExpD0.lean — T46 shared library, P vs NP cell 5' (round 1475). The large-gate loss bound of
  LibAccW66Exp is only needed at one fixed fan-in threshold D0, not at every D >= 1. W66halfD0 (open, a definition):
  for some C, p, q, D0 with 2p < q and D0 >= 1, every circuit computing the second count bit with a top reading the
  number of gates on mod 6 satisfies D0^(2p) n^(2q) <= C (wL D0 + D0)^(2p) (D0 wS + n)^q. w66half_D0: W66halfW gives
  it (D0 = 1). w66d0_W67: W66halfD0 already implies W67 (wL + D0 <= D0 (W + 1), D0 wS + n <= D0 (W + 1 + n), cancel
  D0^(2p), then the arithmetic step LibAccW66Exp.arith with constant C D0^q). This is the form a graph argument
  (round 1473: short 6-divisible blocks only when the fan-in threshold is large) can aim at.
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccW66Exp
namespace LibAccW66ExpD0
set_option autoImplicit false
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccW67Stmt (wiresL W67)
open LibAccW67CubeImp (pw_mono pw_mul)
open LibAccW66Exp (wL wS wL_wS W66halfW pw_add one_pw pw_pos mcancel arith)

/-- **W66halfD0 (open):** the large-gate loss exponent is below one half at one fixed fan-in threshold D0. -/
def W66halfD0 : Prop := ∃ C p q D0 : Nat, p + p < q ∧ 1 ≤ D0 ∧ ∀ (n : Nat) (G : List (List Nat × Nat)) (psi : Nat → Bool),
  (∀ x : List Bool, x.length = n → psi (md 6 (cntGW G x)) = b2t (cntB x)) →
  D0 ^ (p + p) * n ^ (q + q) ≤ C * (wL D0 G n + D0) ^ (p + p) * (D0 * wS D0 G n + n) ^ q

theorem w66half_D0 (h : W66halfW) : W66halfD0 :=
  match h with
  | ⟨C, p, q, hpq, hb⟩ => ⟨C, p, q, 1, hpq, Nat.le_refl 1, fun n G psi hC => hb n 1 G psi (Nat.le_refl 1) hC⟩

theorem lw (D W L : Nat) (hD : 1 ≤ D) (hL : L ≤ W) : L + D ≤ D * (W + 1) := by
  have h1 : L ≤ D * W := Nat.le_trans hL (Nat.le_trans (Nat.le_of_eq (Nat.one_mul W).symm) (Nat.mul_le_mul_right W hD))
  have h2 : D * W + D = D * (W + 1) := by show D * W + D = D * (W + 1); lib_nat
  exact Nat.le_trans (Nat.add_le_add_right h1 D) (Nat.le_of_eq h2)

theorem sw (D W S n : Nat) (hD : 1 ≤ D) (hS : S ≤ W) : D * S + n ≤ D * (W + 1 + n) := by
  have h1 : n ≤ D * n := Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul_right n hD)
  have h2 : D * S ≤ D * (W + 1) := Nat.mul_le_mul_left D (Nat.le_trans hS (Nat.le_add_right W 1))
  have h3 : D * (W + 1) + D * n = D * (W + 1 + n) := by
    generalize W + 1 = u
    show D * u + D * n = D * (u + n)
    lib_nat
  exact Nat.le_trans (Nat.add_le_add h2 h1) (Nat.le_of_eq h3)

/-- **W66halfD0 implies W67.** -/
theorem w66d0_W67 (h : W66halfD0) : W67 := by
  obtain ⟨C, p, q, D0, hpq, hD, hb⟩ := h
  let K := C * D0 ^ q
  refine ⟨K * 2 ^ q * (K * 2 ^ q) + K * 2 ^ q, q + q, p + p + q, Nat.add_lt_add_right hpq q, ?_⟩
  intro n G psi hC
  have h0 := hb n G psi hC
  have eW := wL_wS D0 G n
  have hLw : wL D0 G n ≤ wiresL G n := by
    rw [← eW]
    exact Nat.le_add_right _ _
  have hSw : wS D0 G n ≤ wiresL G n := by
    rw [← eW]
    exact Nat.le_add_left _ _
  have e1 : (wL D0 G n + D0) ^ (p + p) ≤ D0 ^ (p + p) * (wiresL G n + 1) ^ (p + p) := by
    rw [← pw_mul]
    exact pw_mono _ _ (lw D0 (wiresL G n) (wL D0 G n) hD hLw) _
  have e2 : (D0 * wS D0 G n + n) ^ q ≤ D0 ^ q * (wiresL G n + 1 + n) ^ q := by
    rw [← pw_mul]
    exact pw_mono _ _ (sw D0 (wiresL G n) (wS D0 G n) n hD hSw) q
  have e3 : n ^ (q + q) * D0 ^ (p + p) ≤ (K * (wiresL G n + 1) ^ (p + p) * (wiresL G n + 1 + n) ^ q) * D0 ^ (p + p) := by
    refine Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_trans h0 ?_)
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left C e1) e2) (Nat.le_of_eq ?_)
    show C * (D0 ^ (p + p) * (wiresL G n + 1) ^ (p + p)) * (D0 ^ q * (wiresL G n + 1 + n) ^ q)
      = C * D0 ^ q * (wiresL G n + 1) ^ (p + p) * (wiresL G n + 1 + n) ^ q * D0 ^ (p + p)
    generalize D0 ^ (p + p) = a
    generalize D0 ^ q = b
    generalize (wiresL G n + 1) ^ (p + p) = c
    generalize (wiresL G n + 1 + n) ^ q = d
    lib_nat
  have e4 := mcancel _ _ _ (pw_pos D0 hD (p + p)) e3
  exact arith K p q n (wiresL G n + 1) (Nat.le_of_lt hpq) (Nat.le_add_left 1 _) e4

end LibAccW66ExpD0
#print axioms LibAccW66ExpD0.W66halfD0
#print axioms LibAccW66ExpD0.w66half_D0
#print axioms LibAccW66ExpD0.lw
#print axioms LibAccW66ExpD0.sw
#print axioms LibAccW66ExpD0.w66d0_W67
