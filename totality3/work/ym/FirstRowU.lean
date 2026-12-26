/-
  ym/FirstRowU — T45, MK-start: the rows of the first product of the Wilson list for a level S = 64 U with any U ≥ T².
  The level of the reference found in ym/LevelPick is not 64 T² but a larger 64 U.  The exponential gain (32/17)^(32U) is written as a
  power of two, so that what remains is a comparison of a polynomial with 2^(29U):
    pow_nat    17^(32U) 2^(29U) ≤ 32^(32U)
    row_U      **ym/FirstRow.first_row at the level 64 U, with (1+μ) α 4C (64U+1) ≤ μ q 2^(29U) as the only numerical hypothesis**
  Lean 4 core only, no axioms.
-/
import ym.FirstRow
import ym.WilsonStrict

namespace FirstRowU

open YMChain LinkIntegral SU2Char HeatPair MigdalCone SU2CharExp

theorem pw_mul (a b : Nat) : ∀ n, a ^ (b * n) = (a ^ b) ^ n
  | 0 => rfl
  | n + 1 => by
    show a ^ (b * n + b) = (a ^ b) ^ n * a ^ b
    rw [WilsonGoodAll.pw_add, pw_mul a b n]

theorem mul_pw (a b : Nat) : ∀ n, a ^ n * b ^ n = (a * b) ^ n
  | 0 => rfl
  | n + 1 => by
    show a ^ n * a * (b ^ n * b) = (a * b) ^ n * (a * b)
    rw [← mul_pw a b n]
    generalize a ^ n = x
    generalize b ^ n = y
    lib_nat

theorem pow_nat (U : Nat) : 17 ^ (32 * U) * 2 ^ (29 * U) ≤ 32 ^ (32 * U) := by
  rw [pw_mul, pw_mul, pw_mul, mul_pw]
  exact WilsonGoodAll.pw_base _ _ (by decide) U

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem exp_gain (h1 : O.le K.zero K.one) (U : Nat) :
    O.le (K.mul (pwR K (cN K 17) (32 * U)) (cN K (2 ^ (29 * U)))) (pwR K (cN K 32) (32 * U)) := by
  have h := cN_mono K O h1 _ _ (pow_nat U)
  rw [SU2CharExp.cN_mul, WilsonStrict.cN_pw K 17, WilsonStrict.cN_pw K 32] at h
  exact h

variable (F : OField.OF K O)

/-- **one row of the first product, S = 64 U** -/
theorem row_U (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T : Nat)
    (hT : 1 ≤ T) (ht : O.le t (cN K T)) (K' N d U : Nat) (hK : 8 * (T * T) + 1 ≤ K') (hTU : T * T ≤ U) (hN : N + 2 = 32 * U + 32 * U)
    (B : List R) (lB : B.length = N + 2) (gB : L1Full.Good K O B)
    (hb : FlowCmp.Below K O (WilsonCone.wl K O F t (K' + 1) (N + 2)) B) (a b : Nat) (ha : a ≤ 32 * U) (hb' : b ≤ 32 * U)
    (μ α q : R) (hμ : O.le K.zero μ) (hα : O.le K.zero α) (hq : O.le K.zero q) (hB : YMChain.Pos K O (cgc K B B (a + b)))
    (gain : O.le (K.mul (K.mul (K.add K.one μ) α) (cgc K B B (a + b + 1))) (K.mul q (cgc K B B (a + b))))
    (scal : O.le (K.mul (K.mul (K.mul (K.add K.one μ) α) (K.mul (K.mul (cN K 2) (cN K (2 * T * (2 * T) + 2 * (2 * T + 1)))) (cN K 2)))
        (cN K (32 * U + 32 * U + 1)))
      (K.mul (K.mul μ q) (cN K (2 ^ (29 * U))))) :
    O.le (K.mul α (cgc K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (a + b + 1)))
      (K.mul q (cgc K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (a + b))) := by
  have bd := WilsonFlowBig.tN_bounds K O h1 T t ht0 ht
  have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
  have a1 : T ≤ T * T := by
    have a := Nat.mul_le_mul (Nat.le_refl T) hT
    rw [Nat.mul_one] at a
    exact a
  have a2 : T + T ≤ K' + 1 + 2 := by
    refine Nat.le_trans (Nat.add_le_add a1 a1) (Nat.le_trans ?_ (Nat.le_trans hK (Nat.le_add_right K' 3)))
    rw [show 8 * (T * T) + 1 = T * T + T * T + (6 * (T * T) + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := O.le_trans _ _ _ bd.2 (cN_mono K O h1 _ _ a2)
  have UU : 1 ≤ U := Nat.le_trans TT hTU
  have htU := O.le_trans _ _ _ ht (cN_mono K O h1 _ _ (Nat.le_trans a1 hTU))
  have h32 : 1 ≤ 32 * U := Nat.mul_le_mul (show 1 ≤ 32 by decide) UU
  have hl : 32 * U < N + 2 := by
    rw [hN]
    exact Nat.add_le_add_left h32 (32 * U)
  have hS : 2 * T ≤ N + 2 := by
    rw [hN, show 2 * T = T + T by lib_nat]
    have u : T ≤ 32 * U := Nat.le_trans (Nat.le_trans a1 hTU) (by
      have v := Nat.mul_le_mul (show 1 ≤ 32 by decide) (Nat.le_refl U)
      rw [Nat.one_mul] at v
      exact v)
    exact Nat.add_le_add u u
  have hL : 4 * (T * T) + 1 ≤ N + 2 := by
    rw [hN, show 32 * U + 32 * U = 4 * U + 60 * U by lib_nat]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl 4) hTU) (Nat.mul_le_mul (show 1 ≤ 60 by decide) UU)
  have far := FirstRow.wl_far K O F h1 h10 t ht0 htne U UU htU (K' + 1) (N + 1 + d + 1) h2 a b ha hb'
  have p : YMChain.Pos K O (pwR K (cN K 32) (32 * U)) :=
    VLrSeq.pos_pwR K O h1 h10 _ (pos_of_ge_one K O h1 h10 32 (by decide)) _
  have c2 := B2Box.cN_nn K O h1 2
  have xa := WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) a
  have xb := WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) b
  refine RowLow.row_half K O F h1 h10 _ (WilsonCone.wl K O F t (K' + 1) (N + 2)) B N d a b
    (fun j => WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) j)
    (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) lB
    (WilsonGoodAll.wl_good_all K O F h1 h10 t ht0 htne (T * T) TT bd.1 K' (N + 2) hK hL) gB ?_ hb
    (fun j hj => WilsonHalf.wl_half K O F h1 h10 t ht0 htne T hT ht (K' + 1) (N + 1 + d + 1) j (Nat.le_succ_of_le (Nat.le_trans hS hj)))
    (cN K (2 * T * (2 * T) + 2 * (2 * T + 1)))
    (fun M => FirstRow.wl_mass K O F h1 h10 t ht0 htne T hT ht (K' + 1) (N + 1 + d + 1) h2 M) μ α q hμ hα hq hB gain
    (Nat.lt_of_le_of_lt ha hl) (Nat.lt_of_le_of_lt hb' hl) ?_
  · intro j hj
    have hj2 : j < N + 1 + d + 1 := Nat.lt_of_lt_of_le hj (by
      rw [show N + 1 + d + 1 = N + 2 + d by lib_nat]
      exact Nat.le_add_right _ _)
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ (N + 2) 0 j hj, RatioStep.co_lmap K _ (N + 1 + d + 1) 0 j hj2]
  · rw [hN]
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) hα)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 (B2Box.cN_nn K O h1 (2 * T * (2 * T) + 2 * (2 * T + 1)))) c2)
    have g17 := AreaLower.pw_nn K O _ (B2Box.cN_nn K O h1 17) h1 (32 * U)
    have s0 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ xa xb) g17) (UVRec.to_sub K O _ _ scal)
    have s1 := UVRec.nn_add K O _ _ s0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ xa xb) (O.mul_nonneg _ _ hμ hq))
      (UVRec.to_sub K O _ _ (exp_gain K O h1 U)))
    have s2 := O.mul_nonneg _ _ w (UVRec.to_sub K O _ _ far)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ s1 s2) (TripleE.le_of_eq' K O _ _ ?_)
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (32 * U + 32 * U) = u
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) a = x
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) b = y
    generalize pwR K (cN K 17) (32 * U) = g1
    generalize pwR K (cN K 32) (32 * U) = g2
    generalize cN K (2 ^ (29 * U)) = m0
    generalize cN K (32 * U + 32 * U + 1) = m1
    generalize cN K (2 * T * (2 * T) + 2 * (2 * T + 1)) = m2
    generalize cN K 2 = m3
    lib_ring

end FirstRowU

#print axioms FirstRowU.pow_nat
#print axioms FirstRowU.exp_gain
#print axioms FirstRowU.row_U
