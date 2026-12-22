import lib.acc.AccGenWin
import lib.acc.AccMixedExp
/-
  lib/acc/AccGenMain.lean — T46 shared library, P vs NP cell 5' (round 325, wall W55 closed in the top-{0} model).
  General depth-2 MOD_6 formulas (AccGenBlocks.ComputesG: s bottom gates f(Σ_j a_j x_j mod 6) with arbitrary weights a
  and arbitrary gate functions f, top [w0 + Σ w · gate ≡ 0 mod 6]) computing MOD_5. As in AccMixedMain, each window of
  length 2s + 3^k (s < 2 · 3^k) is cut by the Chevalley–Warning point (AccCW4) of the s linear forms Σ_t a_i(t) x_t^2 and
  e_{3^t}(x^2), t < k; the support is a zero-sum block for every gate weight vector (win3) of size 3^k d, 1 ≤ d ≤ 4
  (h0_main). gen_main: C(a + b + 6, b + i) ≤ (s + 1)^2 + 1; gen_exp: on n ≥ (2s + 3^k) · 4 (2b + 8) bits,
  2^(b+1) ≤ (s + 1)^2 + 1, so s = Ω(n / log n).
    vwG, fw, hd_fw, hp_fw, xw, cwG_fn, Ew, Ew_at, win_sw, win_cnt, win3, h0_main, gen_main, gen_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccGenMain
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind ch5)
open LibAccCompress (winS)
open LibAccCW1 (evL sumAll sumAll_congr)
open LibAccCW2 (linL linV evL_lin lenLe lenLe_lin)
open LibAccCW3 (srchNZ nz_some nz_none sumAll_md Box)
open LibAccCW4 (posL sumD polyGV polyG_md allG allG_ext allG_zero allG_spec indG cwg_sum)
open LibAccESym (esL len_es lenEq_le lenEq_pos cntNZ es_ch)
open LibAccLucasT (pw3 digits_zero)
open LibAccMixedCW (oX lin_sw)
open LibAccMixedMain (add_sub_l dw sumD_fw posL_lin pw3_pos cnt_le cnt_pos md5_pw3 md5_prod)
open LibAccMixedExp (pw2 ch5_exp)
open LibAccGenBlocks (ComputesG)
open LibAccGenWin (gA computes_restrictG mixed_winG)

/-- the weight vectors of window w. -/
def vwG (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L w : Nat) (i t : Nat) : Nat := gA Gs i (L * w + t)

/-- the system of window w: s linear forms, then e_{3^t} for t < k. -/
def fw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L w : Nat) (i : Nat) : List (Prod Nat (List Nat)) :=
  cond (Nat.ble (i + 1) Gs.length) (linL (vwG Gs L w i) L) (esL L (pw3 (i - Gs.length)))

theorem hd_fw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L w : Nat) : ∀ i, lenLe (dw Gs.length i) (fw Gs L w i) := by
  intro i
  show lenLe (cond (Nat.ble (i + 1) Gs.length) 1 (pw3 (i - Gs.length)))
    (cond (Nat.ble (i + 1) Gs.length) (linL (vwG Gs L w i) L) (esL L (pw3 (i - Gs.length))))
  cases Nat.ble (i + 1) Gs.length
  · exact lenEq_le _ _ (len_es L _)
  · exact lenLe_lin _ L

theorem hp_fw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L w : Nat) : ∀ i, posL (fw Gs L w i) := by
  intro i
  show posL (cond (Nat.ble (i + 1) Gs.length) (linL (vwG Gs L w i) L) (esL L (pw3 (i - Gs.length))))
  cases Nat.ble (i + 1) Gs.length
  · exact lenEq_pos _ (pw3_pos _) _ (len_es L _)
  · exact posL_lin _ L

/-- the window's Chevalley–Warning point. -/
def xw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w : Nat) : Nat → Nat :=
  oX (srchNZ (2 * Gs.length + pw3 k) (indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k)))

theorem cwG_fn (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w : Nat) :
    Box (xw Gs k w) ∧ (∃ j, j < 2 * Gs.length + pw3 k ∧ xw Gs k w j ≠ 0) ∧
    ∀ i, i < Gs.length + k → md 3 (evL (fw Gs (2 * Gs.length + pw3 k) w i) (xw Gs k w)) = 0 := by
  have key : ∀ o, srchNZ (2 * Gs.length + pw3 k) (indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k)) = o →
      Box (oX o) ∧ (∃ j, j < 2 * Gs.length + pw3 k ∧ oX o j ≠ 0) ∧
      ∀ i, i < Gs.length + k → md 3 (evL (fw Gs (2 * Gs.length + pw3 k) w i) (oX o)) = 0 := by
    intro o ho
    cases o with
    | some x =>
      match nz_some _ _ x ho with
      | ⟨r1, r2, r3⟩ =>
        refine ⟨r2, r3, allG_spec _ x _ ?_⟩
        cases ha : allG (fw Gs (2 * Gs.length + pw3 k) w) x (Gs.length + k)
        · exact absurd (show indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k) x = 0 by
            show cond (allG _ x _) 1 0 = 0; rw [ha]; rfl) r1
        · rfl
    | none =>
      have e := nz_none _ (indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k))
        (fun x y e => by show cond _ 1 0 = cond _ 1 0; rw [allG_ext _ x y e]) ho
      have c := cwg_sum (fw Gs (2 * Gs.length + pw3 k) w) (dw Gs.length) (hd_fw Gs _ w) (2 * Gs.length + pw3 k)
        (Gs.length + k) (sumD_fw Gs.length k)
      rw [sumAll_md, sumAll_congr _ (fun x => md 3 (polyGV (fw Gs (2 * Gs.length + pw3 k) w) x (Gs.length + k)))
        (indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k)) (fun x => polyG_md _ x _), e] at c
      have z : indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k) (fun _ => 0) = 1 := by
        show cond (allG _ (fun _ => 0) _) 1 0 = 1; rw [allG_zero _ (hp_fw Gs _ w)]; rfl
      rw [z] at c
      exact absurd c (by decide)
  exact key _ rfl

/-- selected elements: E (L · w + t) = [x^w_t ≠ 0]. -/
def Ew (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k : Nat) (j : Nat) : Bool :=
  !Nat.beq (xw Gs k (dv (2 * Gs.length + pw3 k) j) (md (2 * Gs.length + pw3 k) j)) 0

theorem Ew_at (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w t : Nat) (ht : t < 2 * Gs.length + pw3 k) :
    Ew Gs k ((2 * Gs.length + pw3 k) * w + t) = !Nat.beq (xw Gs k w t) 0 := by
  show (!Nat.beq (xw Gs k (dv (2 * Gs.length + pw3 k) ((2 * Gs.length + pw3 k) * w + t))
    (md (2 * Gs.length + pw3 k) ((2 * Gs.length + pw3 k) * w + t))) 0) = _
  rw [(md_unique ht rfl).1, (md_unique ht rfl).2]

theorem win_sw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w : Nat) (a : Nat → Nat) :
    winS (2 * Gs.length + pw3 k) (Ew Gs k) a w
      = sw (fun t => a ((2 * Gs.length + pw3 k) * w + t)) (fun t => !Nat.beq (xw Gs k w t) 0) (2 * Gs.length + pw3 k) :=
  LibAccMod2Affine.sw_congr _ _ _ _ (fun t ht => Ew_at Gs k w t ht)

theorem win_cnt (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w : Nat) :
    winS (2 * Gs.length + pw3 k) (Ew Gs k) (fun _ => 1) w = cntNZ (xw Gs k w) (2 * Gs.length + pw3 k) :=
  win_sw Gs k w (fun _ => 1)

theorem win3 (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k w i : Nat) (hi : i < Gs.length) :
    md 3 (winS (2 * Gs.length + pw3 k) (Ew Gs k) (gA Gs i) w) = 0 := by
  have r := cwG_fn Gs k w
  have e := r.2.2 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have hb : Nat.ble (i + 1) Gs.length = true := Nat.ble_eq_true_of_le hi
  have e2 : md 3 (evL (linL (vwG Gs (2 * Gs.length + pw3 k) w i) (2 * Gs.length + pw3 k)) (xw Gs k w)) = 0 := by
    have q : fw Gs (2 * Gs.length + pw3 k) w i = linL (vwG Gs (2 * Gs.length + pw3 k) w i) (2 * Gs.length + pw3 k) := by
      show cond (Nat.ble (i + 1) Gs.length) _ _ = _; rw [hb]; rfl
    rw [← q]; exact e
  rw [evL_lin, lin_sw _ _ r.1] at e2
  rw [win_sw]
  exact e2

/-- **Every window block has size ≢ 0 (mod 5).** -/
theorem h0_main (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k : Nat) (hs : Gs.length < 2 * pw3 k) (w : Nat) :
    md 5 (winS (2 * Gs.length + pw3 k) (Ew Gs k) (fun _ => 1) w) ≠ 0 := by
  rw [win_cnt]
  have r := cwG_fn Gs k w
  have dz : ∀ t, t < k → md 3 (LibAccWalshCount5.ch (cntNZ (xw Gs k w) (2 * Gs.length + pw3 k)) (pw3 t)) = 0 := by
    intro t ht
    have e := r.2.2 (Gs.length + t) (Nat.add_lt_add_left ht _)
    have hb : Nat.ble (Gs.length + t + 1) Gs.length = false := by
      cases q : Nat.ble (Gs.length + t + 1) Gs.length
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ t)))
    have q : fw Gs (2 * Gs.length + pw3 k) w (Gs.length + t) = esL (2 * Gs.length + pw3 k) (pw3 t) := by
      show cond (Nat.ble (Gs.length + t + 1) Gs.length) _ (esL _ (pw3 (Gs.length + t - Gs.length))) = _
      rw [hb, add_sub_l]; rfl
    rw [q, es_ch _ r.1] at e
    exact e
  match digits_zero k _ dz with
  | ⟨c, hc⟩ =>
    rw [hc]
    have pos := cnt_pos _ _ r.2.1
    have le := cnt_le (xw Gs k w) (2 * Gs.length + pw3 k)
    rw [hc] at pos le
    have c1 : 0 < c := by
      cases c with
      | zero => rw [Nat.mul_zero] at pos; exact absurd pos (Nat.lt_irrefl 0)
      | succ c => exact Nat.succ_pos c
    have c2 : c < 5 := by
      match Nat.lt_or_ge c 5 with
      | .inl h => exact h
      | .inr h =>
        have : pw3 k * 5 ≤ pw3 k * c := Nat.mul_le_mul_left _ h
        have big : 2 * Gs.length + pw3 k < pw3 k * 5 := by
          rw [show pw3 k * 5 = 2 * (2 * pw3 k) + pw3 k by lib_nat]
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hs (by decide)) _
        exact absurd (Nat.lt_of_lt_of_le big (Nat.le_trans this le)) (Nat.lt_irrefl _)
    exact md5_prod _ c (md5_pw3 k) c1 c2

/-- **Main theorem (cell 5', wall W55): a general depth-2 MOD_6 formula (bottom gates f(Σ a_j x_j mod 6) with arbitrary
  weights a and gate functions f — shifted, weighted, any accepting set — top accepting set {0}) with s gates computing
  MOD_5 on (2s + 3^k) · W bits, s < 2 · 3^k and 4 (a + b + 6) ≤ W, satisfies C(a + b + 6, b + i) ≤ (s + 1)^2 + 1 for some
  i ∈ {1..4}.** -/
theorem gen_main (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k W w0 a b : Nat)
    (hs : Gs.length < 2 * pw3 k) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesG ((2 * Gs.length + pw3 k) * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) :=
  mixed_winG Gs (2 * Gs.length + pw3 k) W w0 a b (Ew Gs k) (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _))
    (fun w i hi => win3 Gs k w i hi) (fun w => h0_main Gs k hs w) hW hf

/-- **Exponential form: on n ≥ (2s + 3^k) · 4 (2b + 8) bits, 2^(b+1) ≤ (s + 1)^2 + 1.** -/
theorem gen_exp (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k n b w0 : Nat)
    (hs : Gs.length < 2 * pw3 k) (hn : (2 * Gs.length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesG n w0 Gs) : pw2 (b + 1) ≤ (Gs.length + 1) * (Gs.length + 1) + 1 :=
  ch5_exp b (Gs.length + 1)
    (gen_main Gs k (4 * (b + 2 + 2 + b + 4)) w0 (b + 2) b hs (Nat.le_refl _)
      (computes_restrictG n _ w0 Gs hn hf))

end LibAccGenMain

#print axioms LibAccGenMain.hd_fw
#print axioms LibAccGenMain.hp_fw
#print axioms LibAccGenMain.cwG_fn
#print axioms LibAccGenMain.Ew_at
#print axioms LibAccGenMain.win_sw
#print axioms LibAccGenMain.win_cnt
#print axioms LibAccGenMain.win3
#print axioms LibAccGenMain.h0_main
#print axioms LibAccGenMain.gen_main
#print axioms LibAccGenMain.gen_exp
