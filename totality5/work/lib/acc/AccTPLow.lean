/-
  lib/acc/AccTPLow.lean — T46 shared library, P vs NP cell 5' (round 248, route (ii) for moduli 3^j): the depth of the
  MOD 3^j removal and **Smolensky's lower bound for moduli 3, 9, ..., 3^J**. dpA (tP J f) ≤ (3^J + 3)·dpA f (dp_tP);
  hence if an AF formula f whose MOD gates have moduli 3^j (j ≤ J), with OR/AND fan-in ≤ K (J ≤ K, 2 ≤ K) and
  depth h, computes the parity of 2m bits, then for every t ≥ 1 with 16((2t)^((3^J+3)h) + 1)² ≤ 3m + 1,
  3^t ≤ 4 · szA (tP J f) (smol_lowerP).
    dpL_dl, dp_gate, dp_tP, dpL_tP, smol_lowerP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTP
import lib.acc.AccT9Low

namespace LibAccTPLow
open Found.Pnp815 LibAccMod9 LibAccT9Low LibAccSubsK LibAccTP LibAccF3Ap LibAccF3Par LibAccF3Lower LibAccEwAF2 LibAccEwAF3 LibAccEwAF4

theorem dpL_dl (B J : Nat) : ∀ j L, j ≤ J → dpL L ≤ B → dpL (dl j L) ≤ B + 3 ^ J + 2
  | 0, _, _, _ => Nat.zero_le _
  | j + 1, L, hj, hL => by
    show Nat.max (dpL (subsK L (3 ^ j)) + 1) (dpL (dl j L)) ≤ B + 3 ^ J + 2
    refine max_le _ _ _ ?_ (dpL_dl B J j L (Nat.le_of_succ_le hj) hL)
    have h1 := dpL_subsK B L (3 ^ j) hL
    have h2 : 3 ^ j ≤ 3 ^ J := LibAccEwParam.pow_le_exp (by decide) (Nat.le_of_succ_le hj)
    exact Nat.succ_le_succ (Nat.le_trans h1 (Nat.succ_le_succ (Nat.add_le_add_left h2 B)))

theorem dp_gate (D a b : Nat) (hD : 1 ≤ D) (h : a ≤ D * b) : a + 1 ≤ D * (b + 1) := by
  have e : D * (b + 1) = D * b + D := by lib_nat
  rw [e]; exact Nat.add_le_add h hD

mutual
/-- **dpA (tP J f) ≤ (3^J + 3)·dpA f.** -/
theorem dp_tP (J : Nat) : ∀ f : AF, dpA (tP J f) ≤ (3 ^ J + 3) * dpA f
  | .var _ => Nat.zero_le _
  | .neg f => dp_tP J f
  | .andG l => dp_gate _ _ _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) (dpL_tP J l)
  | .orG l => dp_gate _ _ _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) (dpL_tP J l)
  | .modG m l => by
    show dpL (dl (e3 J m) (tPL J l)) + 1 ≤ (3 ^ J + 3) * (dpL l + 1)
    have h := dpL_dl _ J (e3 J m) (tPL J l) (e3_le J m) (dpL_tP J l)
    have e : (3 ^ J + 3) * (dpL l + 1) = (3 ^ J + 3) * dpL l + 3 ^ J + 2 + 1 := by
      generalize 3 ^ J = P; lib_nat
    rw [e]; exact Nat.succ_le_succ h
theorem dpL_tP (J : Nat) : ∀ l : AFL, dpL (tPL J l) ≤ (3 ^ J + 3) * dpL l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (tP J f)) (dpL (tPL J l)) ≤ (3 ^ J + 3) * Nat.max (dpA f) (dpL l)
    exact max_le _ _ _ (Nat.le_trans (dp_tP J f) (Nat.mul_le_mul_left _ (max_l _ _)))
      (Nat.le_trans (dpL_tP J l) (Nat.mul_le_mul_left _ (max_r _ _)))
end

/-- **Smolensky's lower bound for formulas whose moduli are powers of 3.** -/
theorem smol_lowerP (m K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : ModPw J f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t + t) ^ ((3 ^ J + 3) * dpA f) + 1) * ((t + t) ^ ((3 ^ J + 3) * dpA f) + 1)) ≤ 3 * m + 1) :
    3 ^ t ≤ 4 * szA (tP J f) := by
  have hle : (t + t) ^ dpA (tP J f) ≤ (t + t) ^ ((3 ^ J + 3) * dpA f) :=
    LibAccEwParam.pow_le_exp (Nat.le_trans ht (Nat.le_add_left t t)) (dp_tP J f)
  have hsq : ((t + t) ^ dpA (tP J f) + 1) * ((t + t) ^ dpA (tP J f) + 1) ≤
      ((t + t) ^ ((3 ^ J + 3) * dpA f) + 1) * ((t + t) ^ ((3 ^ J + 3) * dpA f) + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
  exact smol_lower m K t ht (tP J f) (modP3_tP J f) (fanK_tP J K hJ hK2 f hK)
    (fun y hy => (ev_tP J (asgB y) f hm).trans (hf y hy)) (Nat.le_trans (Nat.mul_le_mul_left 16 hsq) hD)

end LibAccTPLow

#print axioms LibAccTPLow.dpL_dl
#print axioms LibAccTPLow.dp_gate
#print axioms LibAccTPLow.dp_tP
#print axioms LibAccTPLow.dpL_tP
#print axioms LibAccTPLow.smol_lowerP
