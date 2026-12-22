import lib.acc.AccMixedWin
import lib.acc.AccESym
import lib.acc.AccLucasT
/-
  lib/acc/AccMixedMain.lean — T46 shared library, P vs NP cell 5' (round 321, walls W50 / W50a closed in this model).
  Mixed depth-2 MOD_6 formulas (ComputesM: s gates (w, k, S), k ∈ {2, 3, 6}, bottom gate [|S ∩ x| ≢ 0 mod k] without
  shifts or weights, top accepting set {0}) computing MOD_5 on L · W bits, L = 2s + 3^k with s < 2 · 3^k. In each
  window the Chevalley–Warning search (AccCW4) solves the s linear forms Σ_t [t ∈ S_i] x_t^2 and the k forms
  e_{3^t}(x^2) (t < k) at once; the support B_w is a zero-sum block for every gate set (h3), and by AccESym + Lucas
  (AccLucasT) 3^k divides |B_w|, while 0 < |B_w| ≤ L < 5 · 3^k, so |B_w| ≢ 0 (mod 5) (h0). AccMixedWin then gives
  mixed_main: if 4 (a + b + 6) ≤ W, C(a + b + 6, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1..4}.
    add_sub_l, geo, geo_pw, fw, dw, sumD_lin, sumD_es, sumD_fw, posL_lin, hd_fw, hp_fw, xw, cwG_fn, Ew, Ew_at,
    win_sw, win_cnt, win3, cnt_le, cnt_pos, pw3_pos, md5_pw3, md5_prod, h0_main, mixed_main
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixedMain
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind ch5)
open LibAccTriple (ComputesM)
open LibAccCompress (winS)
open LibAccCW1 (evL sumAll sumAll_congr)
open LibAccCW2 (linL linV evL_lin lenLe lenLe_lin)
open LibAccCW3 (srchNZ nz_some nz_none sumAll_md Box)
open LibAccCW4 (posL sumD polyGV polyG_md allG allG_ext allG_zero allG_spec indG cwg_sum)
open LibAccESym (esL len_es lenEq_le lenEq_pos cntNZ es_ch)
open LibAccLucasT (pw3 digits_zero)
open LibAccMixedCW (gS okK oX vw lin_sw)
open LibAccMixedWin (mixed_win)

theorem add_sub_l : ∀ s t : Nat, s + t - s = t
  | 0, t => by rw [Nat.zero_add]; rfl
  | s + 1, t => by
    rw [show s + 1 + t = (s + t) + 1 by lib_nat, Nat.succ_sub_succ]
    exact add_sub_l s t

def geo : Nat → Nat
  | 0 => 0
  | k + 1 => geo k + pw3 k

theorem geo_pw : ∀ k, geo k + geo k + 1 = pw3 k
  | 0 => rfl
  | k + 1 => by
    show geo k + pw3 k + (geo k + pw3 k) + 1 = 3 * pw3 k
    have e := geo_pw k
    rw [← e]; lib_nat

/-- the system of window w: s linear forms, then e_{3^t} for t < k. -/
def fw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L w : Nat) (i : Nat) : List (Prod Nat (List Nat)) :=
  cond (Nat.ble (i + 1) Gs.length) (linL (vw Gs L w i) L) (esL L (pw3 (i - Gs.length)))

def dw (s : Nat) (i : Nat) : Nat := cond (Nat.ble (i + 1) s) 1 (pw3 (i - s))

theorem sumD_lin (s : Nat) : ∀ r, r ≤ s → sumD (dw s) r = r + r
  | 0, _ => rfl
  | r + 1, h => by
    show sumD (dw s) r + (dw s r + dw s r) = r + 1 + (r + 1)
    rw [sumD_lin s r (Nat.le_of_succ_le h)]
    show r + r + (cond (Nat.ble (r + 1) s) 1 (pw3 (r - s)) + cond (Nat.ble (r + 1) s) 1 (pw3 (r - s))) = r + 1 + (r + 1)
    rw [Nat.ble_eq_true_of_le h]
    show r + r + (1 + 1) = r + 1 + (r + 1)
    lib_nat

theorem sumD_es (s : Nat) : ∀ k, sumD (dw s) (s + k) = s + s + (geo k + geo k)
  | 0 => by rw [Nat.add_zero, sumD_lin s s (Nat.le_refl s)]; rfl
  | k + 1 => by
    show sumD (dw s) (s + k) + (dw s (s + k) + dw s (s + k)) = s + s + (geo k + pw3 k + (geo k + pw3 k))
    rw [sumD_es s k]
    have hb : Nat.ble (s + k + 1) s = false := by
      cases e : Nat.ble (s + k + 1) s
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right s k)))
    show s + s + (geo k + geo k) + (cond (Nat.ble (s + k + 1) s) 1 (pw3 (s + k - s)) + cond (Nat.ble (s + k + 1) s) 1 (pw3 (s + k - s))) = _
    rw [hb, add_sub_l]
    show s + s + (geo k + geo k) + (pw3 k + pw3 k) = s + s + (geo k + pw3 k + (geo k + pw3 k))
    generalize geo k = g; generalize pw3 k = p
    lib_nat

theorem sumD_fw (s k : Nat) : sumD (dw s) (s + k) < 2 * s + pw3 k := by
  rw [sumD_es, ← geo_pw k]
  show s + s + (geo k + geo k) < 2 * s + (geo k + geo k + 1)
  rw [show 2 * s + (geo k + geo k + 1) = s + s + (geo k + geo k) + 1 by lib_nat]
  exact Nat.lt_succ_self _

theorem posL_lin (c : Nat → Nat) : ∀ N, posL (linL c N)
  | 0 => trivial
  | N + 1 => ⟨Nat.succ_pos 0, posL_lin c N⟩

theorem pw3_pos : ∀ t, 0 < pw3 t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (by decide) (pw3_pos t)

theorem hd_fw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L w : Nat) : ∀ i, lenLe (dw Gs.length i) (fw Gs L w i) := by
  intro i
  show lenLe (cond (Nat.ble (i + 1) Gs.length) 1 (pw3 (i - Gs.length)))
    (cond (Nat.ble (i + 1) Gs.length) (linL (vw Gs L w i) L) (esL L (pw3 (i - Gs.length))))
  cases Nat.ble (i + 1) Gs.length
  · exact lenEq_le _ _ (len_es L _)
  · exact lenLe_lin _ L

theorem hp_fw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L w : Nat) : ∀ i, posL (fw Gs L w i) := by
  intro i
  show posL (cond (Nat.ble (i + 1) Gs.length) (linL (vw Gs L w i) L) (esL L (pw3 (i - Gs.length))))
  cases Nat.ble (i + 1) Gs.length
  · exact lenEq_pos _ (pw3_pos _) _ (len_es L _)
  · exact posL_lin _ L

/-- the window's Chevalley–Warning point. -/
def xw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w : Nat) : Nat → Nat :=
  oX (srchNZ (2 * Gs.length + pw3 k) (indG (fw Gs (2 * Gs.length + pw3 k) w) (Gs.length + k)))

theorem cwG_fn (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w : Nat) :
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
def Ew (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k : Nat) (j : Nat) : Bool :=
  !Nat.beq (xw Gs k (dv (2 * Gs.length + pw3 k) j) (md (2 * Gs.length + pw3 k) j)) 0

theorem Ew_at (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w t : Nat) (ht : t < 2 * Gs.length + pw3 k) :
    Ew Gs k ((2 * Gs.length + pw3 k) * w + t) = !Nat.beq (xw Gs k w t) 0 := by
  show (!Nat.beq (xw Gs k (dv (2 * Gs.length + pw3 k) ((2 * Gs.length + pw3 k) * w + t))
    (md (2 * Gs.length + pw3 k) ((2 * Gs.length + pw3 k) * w + t))) 0) = _
  rw [(md_unique ht rfl).1, (md_unique ht rfl).2]

theorem win_sw (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w : Nat) (a : Nat → Nat) :
    winS (2 * Gs.length + pw3 k) (Ew Gs k) a w
      = sw (fun t => a ((2 * Gs.length + pw3 k) * w + t)) (fun t => !Nat.beq (xw Gs k w t) 0) (2 * Gs.length + pw3 k) :=
  LibAccMod2Affine.sw_congr _ _ _ _ (fun t ht => Ew_at Gs k w t ht)

theorem win_cnt (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w : Nat) :
    winS (2 * Gs.length + pw3 k) (Ew Gs k) (fun _ => 1) w = cntNZ (xw Gs k w) (2 * Gs.length + pw3 k) :=
  win_sw Gs k w (fun _ => 1)

theorem win3 (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k w i : Nat) (hi : i < Gs.length) :
    md 3 (winS (2 * Gs.length + pw3 k) (Ew Gs k) (ind (gS Gs i)) w) = 0 := by
  have r := cwG_fn Gs k w
  have e := r.2.2 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  have hb : Nat.ble (i + 1) Gs.length = true := Nat.ble_eq_true_of_le hi
  have e2 : md 3 (evL (linL (vw Gs (2 * Gs.length + pw3 k) w i) (2 * Gs.length + pw3 k)) (xw Gs k w)) = 0 := by
    have q : fw Gs (2 * Gs.length + pw3 k) w i = linL (vw Gs (2 * Gs.length + pw3 k) w i) (2 * Gs.length + pw3 k) := by
      show cond (Nat.ble (i + 1) Gs.length) _ _ = _; rw [hb]; rfl
    rw [← q]; exact e
  rw [evL_lin, lin_sw _ _ r.1] at e2
  rw [win_sw]
  exact e2

theorem cnt_le (x : Nat → Nat) : ∀ N, cntNZ x N ≤ N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show cntNZ x N + cond (!Nat.beq (x N) 0) 1 0 ≤ N + 1
    exact Nat.add_le_add (cnt_le x N) (by cases (!Nat.beq (x N) 0) <;> decide)

theorem cnt_pos (x : Nat → Nat) : ∀ N, (∃ j, j < N ∧ x j ≠ 0) → 0 < cntNZ x N
  | 0, ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | N + 1, ⟨j, hj, hx⟩ => by
    show 0 < cntNZ x N + cond (!Nat.beq (x N) 0) 1 0
    match Nat.lt_or_ge j N with
    | .inl hl => exact Nat.lt_of_lt_of_le (cnt_pos x N ⟨j, hl, hx⟩) (Nat.le_add_right _ _)
    | .inr hg =>
      have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [← e, LibAccMod2Affine.beq_ne hx]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left _ _)

theorem md5_pw3 : ∀ t, md 5 (pw3 t) ≠ 0
  | 0 => by decide
  | t + 1 => by
    show md 5 (3 * pw3 t) ≠ 0
    rw [md_mul (by decide : 0 < 5)]
    have h := md5_pw3 t
    have hl := md_lt (by decide : 0 < 5) (pw3 t)
    revert h
    generalize md 5 (pw3 t) = r at hl
    match r, hl with
    | 0, _ => intro h; exact absurd rfl h
    | 1, _ => intro _; decide
    | 2, _ => intro _; decide
    | 3, _ => intro _; decide
    | 4, _ => intro _; decide
    | k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

theorem md5_prod (P q : Nat) (hP : md 5 P ≠ 0) (hq1 : 0 < q) (hq2 : q < 5) : md 5 (P * q) ≠ 0 := by
  rw [md_mul (by decide : 0 < 5), md_of_lt (by decide : 0 < 5) hq2]
  have hl := md_lt (by decide : 0 < 5) P
  revert hP
  generalize md 5 P = r at hl
  intro hP
  match r, hl with
  | 0, _ => exact absurd rfl hP
  | 1, _ =>
    match q, hq2 with
    | 0, _ => exact absurd hq1 (Nat.lt_irrefl 0)
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))
  | 2, _ =>
    match q, hq2 with
    | 0, _ => exact absurd hq1 (Nat.lt_irrefl 0)
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))
  | 3, _ =>
    match q, hq2 with
    | 0, _ => exact absurd hq1 (Nat.lt_irrefl 0)
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))
  | 4, _ =>
    match q, hq2 with
    | 0, _ => exact absurd hq1 (Nat.lt_irrefl 0)
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))
  | k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

/-- **Every window block has size ≢ 0 (mod 5).** -/
theorem h0_main (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k : Nat) (hs : Gs.length < 2 * pw3 k) (w : Nat) :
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

/-- **Main theorem (cell 5', walls W50/W50a): a mixed depth-2 MOD_6 formula with s gates (MOD_2 / MOD_3 / MOD_6 bottom
  gates without shifts, top accepting set {0}) computing MOD_5 on (2s + 3^k) · W bits, s < 2 · 3^k and
  4 (a + b + 6) ≤ W, satisfies C(a + b + 6, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1..4}.** -/
theorem mixed_main (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (k W w0 a b : Nat) (hk : okK Gs)
    (hs : Gs.length < 2 * pw3 k) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesM ((2 * Gs.length + pw3 k) * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) :=
  mixed_win Gs (2 * Gs.length + pw3 k) W w0 a b (Ew Gs k) (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _)) hk
    (fun w i hi => win3 Gs k w i hi) (fun w => h0_main Gs k hs w) hW hf

end LibAccMixedMain

#print axioms LibAccMixedMain.add_sub_l
#print axioms LibAccMixedMain.geo_pw
#print axioms LibAccMixedMain.sumD_lin
#print axioms LibAccMixedMain.sumD_es
#print axioms LibAccMixedMain.sumD_fw
#print axioms LibAccMixedMain.posL_lin
#print axioms LibAccMixedMain.pw3_pos
#print axioms LibAccMixedMain.hd_fw
#print axioms LibAccMixedMain.hp_fw
#print axioms LibAccMixedMain.cwG_fn
#print axioms LibAccMixedMain.Ew_at
#print axioms LibAccMixedMain.win_sw
#print axioms LibAccMixedMain.win_cnt
#print axioms LibAccMixedMain.win3
#print axioms LibAccMixedMain.cnt_le
#print axioms LibAccMixedMain.cnt_pos
#print axioms LibAccMixedMain.md5_pw3
#print axioms LibAccMixedMain.md5_prod
#print axioms LibAccMixedMain.h0_main
#print axioms LibAccMixedMain.mixed_main
