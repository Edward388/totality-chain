/-
  lib/acc/AccW66Ineq.lean — T46 shared library, P vs NP cell 5' (round 1343, the W66 bound in one inequality).
  w66_final: for a depth-2 MOD_6 circuit (k large gates, small gates of fan-in at most D >= 2, top reading the number
  of gates on mod 6) computing the second count bit on n inputs there are m and distinct inputs ps with
  n^2 <= 2 c^2 (m^2 + 1) and m^2 <= 44 D S + 22 D m, c = (k+1)(k+2)(2k+1), S = sumDeg G ps (small-gate wires into ps).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Sq
namespace LibAccW66Ineq
open LibMod (md dv)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)

theorem le_succ_mul (b M : Nat) (hb : 0 < b) : M ≤ b * (dv b M + 1) := by
  have hs := LibMod.spec b M
  have hr := LibMod.md_lt hb M
  generalize dv b M = q at hs
  generalize md b M = r at hs hr
  have e : b * (q + 1) = b * q + b := by generalize b = B; lib_nat
  rw [e, hs]; exact Nat.add_le_add_left (Nat.le_of_lt hr) _

theorem sq_two (m : Nat) : (m + 1) * (m + 1) ≤ 2 * (m * m + 1) := by
  have h : 2 * m ≤ m * m + 1 := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ k =>
      have e1 : 2 * (k + 1) = k + k + 2 := by lib_nat
      have e2 : (k + 1) * (k + 1) + 1 = k * k + (k + k + 2) := by lib_nat
      rw [e1, e2]; exact Nat.le_add_left _ _
  have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by lib_nat
  have e' : 2 * (m * m + 1) = m * m + (m * m + 1) + 1 := by lib_nat
  rw [e, e']; exact Nat.add_le_add_right (Nat.add_le_add_left h _) _

theorem mul_sq_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

/-- **w66_final.** -/
theorem w66_final (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hD : 2 ≤ D) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) :
    ∃ m : Nat, ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      n * n ≤ 2 * (((L.length + 1) * (L.length + 2) * (2 * L.length + 1)) * ((L.length + 1) * (L.length + 2) * (2 * L.length + 1))) * (m * m + 1) ∧
      m * m ≤ 44 * D * sumDeg G ps + 22 * D * m := by
  obtain ⟨M, hM, ps, hnd, hlt, hsq⟩ := LibAccW66Sq.w66_sq n L G psi hc x hx D hD hfan
  refine ⟨dv (2 * L.length + 1) M, ps, hnd, hlt, ?_, hsq⟩
  generalize hk : L.length = k at hM hsq ⊢
  have hb : 0 < 2 * k + 1 := Nat.succ_pos _
  have h1 := le_succ_mul (2 * k + 1) M hb
  generalize dv (2 * k + 1) M = m at h1 hsq ⊢
  generalize (k + 1) * (k + 2) = A at hM ⊢
  have hn : n ≤ A * (2 * k + 1) * (m + 1) := by
    have e : A * (2 * k + 1) * (m + 1) = A * ((2 * k + 1) * (m + 1)) := by
      generalize 2 * k + 1 = B; generalize m + 1 = C; lib_nat
    rw [e]; exact Nat.le_trans hM (Nat.mul_le_mul_left A h1)
  generalize A * (2 * k + 1) = c at hn ⊢
  have a := mul_sq_le hn
  have e : c * (m + 1) * (c * (m + 1)) = c * c * ((m + 1) * (m + 1)) := by
    generalize m + 1 = Q; lib_nat
  rw [e] at a
  have b := Nat.mul_le_mul_left (c * c) (sq_two m)
  have e2 : c * c * (2 * (m * m + 1)) = 2 * (c * c) * (m * m + 1) := by
    generalize m * m + 1 = Q; lib_nat
  rw [e2] at b
  exact Nat.le_trans a b

end LibAccW66Ineq

#print axioms LibAccW66Ineq.le_succ_mul
#print axioms LibAccW66Ineq.sq_two
#print axioms LibAccW66Ineq.mul_sq_le
#print axioms LibAccW66Ineq.w66_final
