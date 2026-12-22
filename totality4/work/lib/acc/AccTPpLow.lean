/-
  lib/acc/AccTPpLow.lean — T46 shared library, P vs NP cell 5' (round 266, route (ii) for prime powers p^j): the depth
  of the MOD p^j removal and **Smolensky's lower bound for moduli p, p², ..., p^J (p an odd prime)**.
  dpA (tPp J f) ≤ (p^J + 3)·dpA f (dp_tPp); hence if an AF formula f whose MOD gates have moduli p^j (j ≤ J), with
  OR/AND fan-in ≤ K (J ≤ K, 2 ≤ K) and depth h, computes the parity of 2m bits, then for every t ≥ 1 with
  16(((p−1)t)^((p^J+3)h) + 1)² ≤ 3m + 1,  p^t ≤ 4 · szA (tPp J f)  (smol_lowerPp).
    dpL_dlP, dp_gateP, dp_tPp, dpL_tPp, smol_lowerPp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTPp
import lib.acc.AccTPLow
import lib.acc.AccFpLower

namespace LibAccTPpLow
open Found.Pnp815 LibAccMod9 LibAccT9Low LibAccSubsK LibAccTPp LibAccF3Ap LibAccF3Par LibAccEwAF2 LibAccEwAF3 LibAccEwAF4
  LibAccFpAp LibAccFpLower

theorem dpL_dlP (k B J : Nat) : ∀ j L, j ≤ J → dpL L ≤ B → dpL (dlP k j L) ≤ B + (k + 1) ^ J + 2
  | 0, _, _, _ => Nat.zero_le _
  | j + 1, L, hj, hL => by
    show Nat.max (dpL (subsK L ((k + 1) ^ j)) + 1) (dpL (dlP k j L)) ≤ B + (k + 1) ^ J + 2
    refine max_le _ _ _ ?_ (dpL_dlP k B J j L (Nat.le_of_succ_le hj) hL)
    have h1 := dpL_subsK B L ((k + 1) ^ j) hL
    have h2 : (k + 1) ^ j ≤ (k + 1) ^ J := LibAccEwParam.pow_le_exp (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_succ_le hj)
    exact Nat.succ_le_succ (Nat.le_trans h1 (Nat.succ_le_succ (Nat.add_le_add_left h2 B)))

theorem dp_gateP (D a b : Nat) (hD : 1 ≤ D) (h : a ≤ D * b) : a + 1 ≤ D * (b + 1) := by
  have e : D * (b + 1) = D * b + D := by lib_nat
  rw [e]; exact Nat.add_le_add h hD

mutual
/-- **dpA (tPp J f) ≤ (p^J + 3)·dpA f.** -/
theorem dp_tPp (k J : Nat) : ∀ f : AF, dpA (tPp k J f) ≤ ((k + 1) ^ J + 3) * dpA f
  | .var _ => Nat.zero_le _
  | .neg f => dp_tPp k J f
  | .andG l => dp_gateP _ _ _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) (dpL_tPp k J l)
  | .orG l => dp_gateP _ _ _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) (dpL_tPp k J l)
  | .modG m l => by
    show dpL (dlP k (eP k J m) (tPLp k J l)) + 1 ≤ ((k + 1) ^ J + 3) * (dpL l + 1)
    have h := dpL_dlP k _ J (eP k J m) (tPLp k J l) (eP_le k J m) (dpL_tPp k J l)
    have e : ((k + 1) ^ J + 3) * (dpL l + 1) = ((k + 1) ^ J + 3) * dpL l + (k + 1) ^ J + 2 + 1 := by
      generalize (k + 1) ^ J = P; lib_nat
    rw [e]; exact Nat.succ_le_succ h
theorem dpL_tPp (k J : Nat) : ∀ l : AFL, dpL (tPLp k J l) ≤ ((k + 1) ^ J + 3) * dpL l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (tPp k J f)) (dpL (tPLp k J l)) ≤ ((k + 1) ^ J + 3) * Nat.max (dpA f) (dpL l)
    exact max_le _ _ _ (Nat.le_trans (dp_tPp k J f) (Nat.mul_le_mul_left _ (max_l _ _)))
      (Nat.le_trans (dpL_tPp k J l) (Nat.mul_le_mul_left _ (max_r _ _)))
end

/-- **Smolensky's lower bound for formulas whose moduli are powers of an odd prime p.** -/
theorem smol_lowerPp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (m K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : ModPpw k J f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * szA (tPp k J f) := by
  have htk : 1 ≤ t * k := Nat.mul_le_mul ht hk
  have hle : (t * k) ^ dpA (tPp k J f) ≤ (t * k) ^ (((k + 1) ^ J + 3) * dpA f) :=
    LibAccEwParam.pow_le_exp htk (dp_tPp k J f)
  have hsq : ((t * k) ^ dpA (tPp k J f) + 1) * ((t * k) ^ dpA (tPp k J f) + 1) ≤
      ((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
  exact smol_lowerFp k hk hq hO hh m K t ht (tPp k J f) (modPp_tPp k J f) (fanK_tPp k J K hJ hK2 f hK)
    (fun y hy => (ev_tPp k hq J (asgB y) f hm).trans (hf y hy)) (Nat.le_trans (Nat.mul_le_mul_left 16 hsq) hD)

end LibAccTPpLow

#print axioms LibAccTPpLow.dpL_dlP
#print axioms LibAccTPpLow.dp_gateP
#print axioms LibAccTPpLow.dp_tPp
#print axioms LibAccTPpLow.dpL_tPp
#print axioms LibAccTPpLow.smol_lowerPp
