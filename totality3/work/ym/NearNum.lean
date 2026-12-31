/-
  ym/NearNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16w): the size of the cells in ym/NearPick is the cost of one step times the
  square of a logarithm.
    pick    **for all K and p there are A and C, and for every S ≥ 1 there are l, e, Q', M with 2^l ≤ S, 32 · 2^e S ≤ Q'², M + 7 = 4 Q'² 2^e, K (M + 8)^p ≤ 2^(2^e),
            2^e ≤ A (l + 1) and M + 8 ≤ C S (l + 1)²**
  S stands for a natural bound of BlockPick.Sc, the cost of one step for the closing links.  The hypotheses of ym/NearPick on 2^m, m = 2^e, compare it with the
  volume (48 (M+8)³)^j of the cells and with ι² C₀; those which are at most a power of M + 8 are covered by K and p.  That ι and δ can be chosen so, and
  GoodHol with C₀ uniform in the box, are not shown here; Band0 and T45 stay open.
  Natural numbers.  Lean 4 core only, no axioms.
-/
import ym.NumGrow

namespace NearNum

open BoxNum (pa pm pmo pmu lt2 ge1 pow2 sc1)
open NumGrow (two_ex up_ex lg_pow)

theorem shape (h S w : Nat) (hw : w * w ≤ 4 * (64 * (h * S))) (hh : 1 ≤ h * h * S) : 4 * (w * w) * (h * 2) + 1 ≤ 2049 * (h * h * S) := by
  refine Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.mul_le_mul_right (h * 2) (Nat.mul_le_mul_left 4 hw)) (Nat.le_of_eq ?_))) (sc1 2048 _ hh)
  show 4 * (4 * (64 * (h * S))) * (h * 2) = 4 * 4 * 64 * 2 * (h * h * S)
  generalize (4 : Nat) = a
  generalize (64 : Nat) = b
  generalize (2 : Nat) = c
  lib_nat

/-- **the numbers of ym/NearPick** -/
theorem pick (K p : Nat) : ∃ A C, ∀ S, 1 ≤ S → ∃ l e Q' M, 2 ^ l ≤ S ∧ 1 ≤ Q' ∧ 32 * 2 ^ e * S ≤ Q' * Q' ∧ M + 7 = 4 * (Q' * Q') * 2 ^ e ∧
    K * (M + 8) ^ p ≤ 2 ^ (2 ^ e) ∧ 2 ^ e ≤ A * (l + 1) ∧ M + 8 ≤ C * (S * ((l + 1) * (l + 1))) := by
  generalize h0 : K * (2049 ^ p * (p + p + 1) ^ (p + p + 1)) = K0
  refine ⟨4 * (K0 + p + 1), 2049 * (4 * ((K0 + p + 1) * (K0 + p + 1))), fun S S1 => ?_⟩
  obtain ⟨l, l1, l2⟩ := two_ex S S1
  have X1 : 1 ≤ (K0 + p + 1) * (l + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le (K0 + p))) (Nat.succ_le_succ (Nat.zero_le l))
  obtain ⟨e, e1, e2⟩ := up_ex ((K0 + p + 1) * (l + 1)) X1
  have g1 : 1 ≤ 2 ^ e := ge1 2 (by decide) e
  have ee : (2 : Nat) ^ (e + 1) = 2 ^ e * 2 := rfl
  have big : K0 + (l + 1) * p ≤ 2 ^ e := by
    refine Nat.le_trans ?_ e1
    have q : K0 * 1 ≤ K0 * (l + 1) := Nat.mul_le_mul_left K0 (Nat.succ_le_succ (Nat.zero_le l))
    refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (Nat.mul_one K0).symm) q) _) (Nat.le_trans (Nat.le_add_right _ (l + 1)) (Nat.le_of_eq ?_))
    lib_nat
  generalize 2 ^ e = h at *
  have hS : 1 ≤ h * S := Nat.mul_le_mul g1 S1
  have hh : 1 ≤ h * h * S := Nat.mul_le_mul (Nat.mul_le_mul g1 g1) S1
  obtain ⟨w, w1, hw, hw'⟩ := BallNum.sq_ex (64 * (h * S)) (Nat.mul_le_mul (show 1 ≤ 64 by decide) hS)
  have low : 7 ≤ 4 * (w * w) * (h * 2) := by
    refine Nat.le_trans (show 7 ≤ 4 * 1 * (1 * 2) by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul w1 w1)) (Nat.mul_le_mul_right 2 g1))
  obtain ⟨M, hM⟩ := ConcHalf.le_ex 7 _ low
  have eM : M + 7 = 4 * (w * w) * (h * 2) := (Nat.add_comm M 7).trans hM.symm
  have up : M + 8 ≤ 2049 * (h * h * S) := by
    show M + 7 + 1 ≤ _
    rw [eM]
    exact shape h S w hw' hh
  refine ⟨l, e + 1, w, M, l1, w1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ee]
    refine Nat.le_trans (Nat.le_of_eq ?_) hw
    show 32 * (_ * 2) * S = 32 * 2 * (_ * S)
    generalize (32 : Nat) = a
    generalize (2 : Nat) = c
    lib_nat
  · rw [ee]
    exact eM
  · have a1 : (h * h) ^ p ≤ (p + p + 1) ^ (p + p + 1) * 2 ^ h := by
      rw [pmu, ← pa]
      refine Nat.le_trans (pmo _ _ (Nat.le_succ h) (p + p)) (Nat.le_trans ?_ (lg_pow (p + p) h))
      show (h + 1) ^ (p + p) ≤ (h + 1) ^ (p + p) * (h + 1)
      exact Nat.le_mul_of_pos_right _ (Nat.succ_le_succ (Nat.zero_le h))
    have a2 : S ^ p ≤ 2 ^ ((l + 1) * p) := by
      rw [pm]
      exact pmo _ _ (Nat.le_trans (Nat.le_succ S) l2) p
    have a3 : (M + 8) ^ p ≤ 2049 ^ p * ((p + p + 1) ^ (p + p + 1) * 2 ^ h * 2 ^ ((l + 1) * p)) := by
      refine Nat.le_trans (pmo _ _ up p) ?_
      rw [pmu, pmu (h * h) S]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul a1 a2)
    have a4 : K0 * 2 ^ ((l + 1) * p) ≤ 2 ^ h := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ K0) (lt2 K0))) ?_
      rw [← pa]
      exact pow2 _ _ big
    have a5 : (2 : Nat) ^ (h * 2) = 2 ^ h * 2 ^ h := by
      rw [show h * 2 = h + h by lib_nat]
      exact pa 2 h h
    rw [ee, a5]
    refine Nat.le_trans (Nat.mul_le_mul_left K a3) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right (2 ^ h) a4))
    rw [← h0]
    generalize (p + p + 1) ^ (p + p + 1) = c
    generalize 2049 ^ p = r
    generalize 2 ^ h = x
    generalize 2 ^ ((l + 1) * p) = y
    lib_nat
  · rw [ee]
    refine Nat.le_trans (Nat.mul_le_mul_right 2 e2) (Nat.le_of_eq ?_)
    show 2 * _ * 2 = 2 * 2 * (K0 + p + 1) * (l + 1)
    generalize (2 : Nat) = c
    generalize K0 + p + 1 = d
    lib_nat
  · refine Nat.le_trans up (Nat.le_trans (Nat.mul_le_mul_left 2049 (Nat.mul_le_mul_right S (Nat.mul_le_mul e2 e2))) (Nat.le_of_eq ?_))
    show _ = 2049 * (2 * 2 * ((K0 + p + 1) * (K0 + p + 1))) * (S * ((l + 1) * (l + 1)))
    generalize (2049 : Nat) = r
    generalize (2 : Nat) = c
    generalize K0 + p + 1 = d
    lib_nat

end NearNum
#print axioms NearNum.shape
#print axioms NearNum.pick
