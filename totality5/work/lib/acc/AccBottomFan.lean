import lib.acc.AccGenMain
import lib.acc.AccCWF2
import lib.acc.AccLucas2
/-
  lib/acc/AccBottomFan.lean — T46 shared library, P vs NP cell 5' (round 330, wall W56: any depth, bottom layer).
  Two-level restriction. Level 1 (F_3, AccGenMain): windows of length L = 2s + 3^k cut by Chevalley–Warning points
  give blocks on which every bottom gate's weights sum to ≡ 0 (mod 3), of size 3^k d ≢ 0 (mod 5); pigeonhole keeps
  s + 2^h windows of one size class c (AccMixedWin.cls_pig). Level 2 (F_2, AccCWF2): over those windows a nonzero 0/1
  vector y solves the s parity forms Σ_b fib_b(a_i) y_b and e_{2^t}(y), t < h (level2); Lucas at 2 (AccLucas2) makes
  |y| = 2^h d', 1 ≤ d' ≤ 4. The input x = union of the chosen blocks has every bottom sum ≡ 0 (mod 6) and |x| ≢ 0
  (mod 5) (bottom_sep). Hence no function of the residues mod 6 of s weighted bottom sums computes MOD_5 on
  n ≥ (2s + 3^k) · 4 (s + 2^h) bits (bottom_fan): any circuit, of any depth, whose bottom layer has s MOD_6-type gates
  f(Σ a_j x_j mod 6) and computes MOD_5 needs (2s + 3^k) · 4 (s + 2^h) > n, i.e. s = Ω(√n).
    es_bin, lin_bin, pw2_pos, md5_pw2, dB, sumE_lin, sumE_es, fF, hd_fF, hp_fF, level2, Lw, Dsel, bmap, bottom_sep,
    vals, vals_zero, bottom_fan
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccBottomFan
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (md6_of sw_false)
open LibAccBlocks (embB fibN swB md3_sw md5_sw)
open LibAccCompress (cntA fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc alvE cls_pig)
open LibAccCW1 (evL)
open LibAccCW2 (linL linV evL_lin lenLe lenLe_lin evL_app appL)
open LibAccCW4 (posL)
open LibAccESym (esL consAll evL_cons evL_appnil len_es lenEq_le lenEq_pos cntNZ)
open LibAccCWF2 (sumE Bin cwB_gen)
open LibAccLucas2 (digits2_zero)
open LibAccMixedExp (pw2)
open LibAccLucasT (pw3)
open LibAccMixedMain (add_sub_l posL_lin cnt_le cnt_pos md5_prod pw3_pos)
open LibAccGenWin (gA)
open LibAccGenMain (Ew win3 h0_main)
open LibAccWalshCount5 (ch ch_zero)

/-- **On 0/1 vectors, e_m(y^2) = C(|supp y|, m) exactly.** -/
theorem es_bin (y : Nat → Nat) (hy : Bin y) : ∀ N m, evL (esL N m) y = ch (cntNZ y N) m
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | N + 1, 0 => by
    show evL (appL (esL N 0) []) y = ch (cntNZ y (N + 1)) 0
    rw [evL_appnil, es_bin y hy N 0, ch_zero, ch_zero]
  | N + 1, m + 1 => by
    show evL (appL (esL N (m + 1)) (consAll N (esL N m))) y = ch (cntNZ y N + cond (!Nat.beq (y N) 0) 1 0) (m + 1)
    rw [evL_app, evL_cons, es_bin y hy N (m + 1), es_bin y hy N m]
    have h := hy N
    generalize y N = u at h ⊢
    generalize cntNZ y N = c
    match u, h with
    | 0, _ =>
      show ch c (m + 1) + 0 * 0 * ch c m = ch c (m + 1)
      generalize ch c m = A
      generalize ch c (m + 1) = B
      lib_nat
    | 1, _ =>
      show ch c (m + 1) + 1 * 1 * ch c m = ch c m + ch c (m + 1)
      generalize ch c m = A
      generalize ch c (m + 1) = B
      lib_nat
    | k + 2, hk => exact absurd hk (fun e => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ e))

theorem lin_bin (c : Nat → Nat) (y : Nat → Nat) (hy : Bin y) : ∀ N, linV c y N = sw c (fun b => !Nat.beq (y b) 0) N
  | 0 => rfl
  | N + 1 => by
    show c N * (y N * y N) + linV c y N = sw c (fun b => !Nat.beq (y b) 0) N + cond (!Nat.beq (y N) 0) (c N) 0
    rw [lin_bin c y hy N]
    have h := hy N
    generalize y N = u at h ⊢
    generalize sw c (fun b => !Nat.beq (y b) 0) N = S
    match u, h with
    | 0, _ => show c N * 0 + S = S + 0; rw [Nat.mul_zero, Nat.zero_add]; exact (Nat.add_zero S).symm
    | 1, _ => show c N * (1 * 1) + S = S + c N; rw [Nat.mul_one, Nat.add_comm]
    | k + 2, hk => exact absurd hk (fun e => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ e))

theorem pw2_pos : ∀ t, 0 < pw2 t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (by decide) (pw2_pos t)

theorem md5_pw2 : ∀ t, md 5 (pw2 t) ≠ 0
  | 0 => by decide
  | t + 1 => by
    show md 5 (2 * pw2 t) ≠ 0
    rw [md_mul (by decide : 0 < 5)]
    have h := md5_pw2 t
    have hl := md_lt (by decide : 0 < 5) (pw2 t)
    revert h
    generalize md 5 (pw2 t) = r at hl
    match r, hl with
    | 0, _ => intro h; exact absurd rfl h
    | 1, _ => intro _; decide
    | 2, _ => intro _; decide
    | 3, _ => intro _; decide
    | 4, _ => intro _; decide
    | k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

def dB (s : Nat) (i : Nat) : Nat := cond (Nat.ble (i + 1) s) 1 (pw2 (i - s))

theorem sumE_lin (s : Nat) : ∀ r, r ≤ s → sumE (dB s) r = r
  | 0, _ => rfl
  | r + 1, h => by
    show sumE (dB s) r + cond (Nat.ble (r + 1) s) 1 (pw2 (r - s)) = r + 1
    rw [sumE_lin s r (Nat.le_of_succ_le h), Nat.ble_eq_true_of_le h]
    rfl

theorem sumE_es (s : Nat) : ∀ h, sumE (dB s) (s + h) + 1 = s + pw2 h
  | 0 => by show sumE (dB s) s + 1 = s + 1; rw [sumE_lin s s (Nat.le_refl s)]
  | h + 1 => by
    show sumE (dB s) (s + h) + cond (Nat.ble (s + h + 1) s) 1 (pw2 (s + h - s)) + 1 = s + 2 * pw2 h
    have hb : Nat.ble (s + h + 1) s = false := by
      cases e : Nat.ble (s + h + 1) s
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right s h)))
    rw [hb, add_sub_l]
    show sumE (dB s) (s + h) + pw2 h + 1 = s + 2 * pw2 h
    have e := sumE_es s h
    generalize sumE (dB s) (s + h) = A at e
    generalize pw2 h = P at e ⊢
    rw [show A + P + 1 = (A + 1) + P by lib_nat, e]
    lib_nat

/-- the level-2 system: s parity forms, then e_{2^t}, t < h. -/
def fF (s : Nat) (Fc : Nat → Nat → Nat) (N : Nat) (i : Nat) : List (Prod Nat (List Nat)) :=
  cond (Nat.ble (i + 1) s) (linL (Fc i) N) (esL N (pw2 (i - s)))

theorem hd_fF (s : Nat) (Fc : Nat → Nat → Nat) (N : Nat) : ∀ i, lenLe (dB s i) (fF s Fc N i) := by
  intro i
  show lenLe (cond (Nat.ble (i + 1) s) 1 (pw2 (i - s))) (cond (Nat.ble (i + 1) s) (linL (Fc i) N) (esL N (pw2 (i - s))))
  cases Nat.ble (i + 1) s
  · exact lenEq_le _ _ (len_es N _)
  · exact lenLe_lin _ N

theorem hp_fF (s : Nat) (Fc : Nat → Nat → Nat) (N : Nat) : ∀ i, posL (fF s Fc N i) := by
  intro i
  show posL (cond (Nat.ble (i + 1) s) (linL (Fc i) N) (esL N (pw2 (i - s))))
  cases Nat.ble (i + 1) s
  · exact lenEq_pos _ (pw2_pos _) _ (len_es N _)
  · exact posL_lin _ N

/-- **Level 2: s parity forms on s + 2^h variables (s < 4 · 2^h) have a common 0/1 zero y with |y| = 2^h d',
  1 ≤ d' ≤ 4.** -/
theorem level2 (s h : Nat) (Fc : Nat → Nat → Nat) (hs : s < 4 * pw2 h) :
    ∃ y, Bin y ∧ (∀ i, i < s → md 2 (linV (Fc i) y (s + pw2 h)) = 0) ∧
      ∃ d, 0 < d ∧ d < 5 ∧ cntNZ y (s + pw2 h) = pw2 h * d := by
  have hlt : sumE (dB s) (s + h) < s + pw2 h := by
    rw [← sumE_es s h]; exact Nat.lt_succ_self _
  match cwB_gen (fF s Fc (s + pw2 h)) (dB s) (hd_fF s Fc _) (hp_fF s Fc _) (s + pw2 h) (s + h) hlt with
  | ⟨y, hy, hnz, hsol⟩ =>
    refine ⟨y, hy, ?_, ?_⟩
    · intro i hi
      have e := hsol i (Nat.lt_of_lt_of_le hi (Nat.le_add_right s h))
      have q : fF s Fc (s + pw2 h) i = linL (Fc i) (s + pw2 h) := by
        show cond (Nat.ble (i + 1) s) _ _ = _; rw [Nat.ble_eq_true_of_le hi]; rfl
      rw [q, evL_lin] at e
      exact e
    · have dz : ∀ t, t < h → md 2 (ch (cntNZ y (s + pw2 h)) (pw2 t)) = 0 := by
        intro t ht
        have e := hsol (s + t) (Nat.add_lt_add_left ht s)
        have hb : Nat.ble (s + t + 1) s = false := by
          cases q : Nat.ble (s + t + 1) s
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right s t)))
        have q : fF s Fc (s + pw2 h) (s + t) = esL (s + pw2 h) (pw2 t) := by
          show cond (Nat.ble (s + t + 1) s) _ (esL _ (pw2 (s + t - s))) = _
          rw [hb, add_sub_l]; rfl
        rw [q, es_bin y hy] at e
        exact e
      match digits2_zero h _ dz with
      | ⟨d, hd⟩ =>
        have pos := cnt_pos y (s + pw2 h) hnz
        have le := cnt_le y (s + pw2 h)
        rw [hd] at pos le
        refine ⟨d, ?_, ?_, hd⟩
        · cases d with
          | zero => rw [Nat.mul_zero] at pos; exact absurd pos (Nat.lt_irrefl 0)
          | succ d => exact Nat.succ_pos d
        · match Nat.lt_or_ge d 5 with
          | .inl q => exact q
          | .inr q =>
            have a1 : pw2 h * 5 ≤ pw2 h * d := Nat.mul_le_mul_left _ q
            have a2 : s + pw2 h < pw2 h * 5 := by
              rw [show pw2 h * 5 = 4 * pw2 h + pw2 h by lib_nat]
              exact Nat.add_lt_add_right hs _
            exact absurd (Nat.lt_of_lt_of_le a2 (Nat.le_trans a1 le)) (Nat.lt_irrefl _)

def Lw (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k : Nat) : Nat := 2 * Gs.length + pw3 k

def Dsel (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k c : Nat) (j : Nat) : Bool :=
  alvE (Lw Gs k) (Ew Gs k) c (dv (Lw Gs k) j) && Ew Gs k j

def bmap (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k c : Nat) (j : Nat) : Nat :=
  cntA (alvE (Lw Gs k) (Ew Gs k) c) (dv (Lw Gs k) j)

/-- **Two-level restriction: some input x makes every weighted bottom sum ≡ 0 (mod 6) while |x| ≢ 0 (mod 5).** -/
theorem bottom_sep (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k h W n : Nat)
    (hs3 : Gs.length < 2 * pw3 k) (hs2 : Gs.length < 4 * pw2 h) (hW : 4 * (Gs.length + pw2 h) ≤ W)
    (hn : (2 * Gs.length + pw3 k) * W ≤ n) :
    ∃ x : Nat → Bool, (∀ i, i < Gs.length → md 6 (sw (gA Gs i) x n) = 0) ∧ md 5 (sw (fun _ => 1) x n) ≠ 0 := by
  have hL : 0 < Lw Gs k := Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _)
  match cls_pig (Lw Gs k) (Ew Gs k) (fun w => h0_main Gs k hs3 w) W (Gs.length + pw2 h) hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match level2 Gs.length h (fun i b => fibN (Dsel Gs k c) (bmap Gs k c) (gA Gs i) (Lw Gs k * W) b) hs2 with
    | ⟨y, hy, hlin, d, hd1, hd2, hcnt⟩ =>
      have hb : ∀ j, j < Lw Gs k * W → Dsel Gs k c j = true → bmap Gs k c j < cntA (alvE (Lw Gs k) (Ew Gs k) c) W :=
        fun j hj hd => beta_lt (Lw Gs k) hL (alvE (Lw Gs k) (Ew Gs k) c) (Ew Gs k) W j hj hd
      refine ⟨trc (Lw Gs k * W) (embB (Dsel Gs k c) (bmap Gs k c) (trc (Gs.length + pw2 h) (fun b => !Nat.beq (y b) 0))),
        ?_, ?_⟩
      · intro i hi
        rw [sw_trunc _ _ (Lw Gs k * W) n hn, swB (Dsel Gs k c) (bmap Gs k c) (gA Gs i) _ _ (Lw Gs k * W) hb]
        apply md6_of
        · rw [sw_trunc _ _ (Gs.length + pw2 h) _ hT, ← lin_bin _ y hy]
          exact hlin i hi
        · exact md3_sw _ _ _ (fun b _ => fib_md3 (Lw Gs k) (alvE (Lw Gs k) (Ew Gs k) c) (Ew Gs k) (gA Gs i) W
            (fun w _ => win3 Gs k w i hi) b)
      · rw [sw_trunc _ _ (Lw Gs k * W) n hn, swB (Dsel Gs k c) (bmap Gs k c) (fun _ => 1) _ _ (Lw Gs k * W) hb,
          md5_sw (fibN (Dsel Gs k c) (bmap Gs k c) (fun _ => 1) (Lw Gs k * W)) c _ _ (fun b hb' => fib_md5 (Lw Gs k) (alvE (Lw Gs k) (Ew Gs k) c) (Ew Gs k) (fun _ => 1) W c hc2
            (fun w hw => Nat.eq_of_beq_eq_true hw) b hb'),
          sw_trunc _ _ (Gs.length + pw2 h) _ hT]
        show md 5 (c * cntNZ y (Gs.length + pw2 h)) ≠ 0
        rw [hcnt, Nat.mul_comm]
        exact md5_prod _ c (md5_prod _ d (md5_pw2 h) hd1 hd2) hc1 hc2

/-- the residues mod 6 of the bottom sums. -/
def vals (n : Nat) (x : Nat → Bool) : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))) → List Nat
  | [] => []
  | g :: Gs => md 6 (sw g.2.1 x n) :: vals n x Gs

theorem vals_zero (n : Nat) (x : Nat → Bool) : ∀ Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))),
    (∀ i, i < Gs.length → md 6 (sw (gA Gs i) x n) = 0) → vals n x Gs = vals n (fun _ => false) Gs
  | [], _ => rfl
  | g :: Gs, h => by
    have e0 : md 6 (sw g.2.1 x n) = 0 := h 0 (Nat.succ_pos _)
    show md 6 (sw g.2.1 x n) :: vals n x Gs = md 6 (sw g.2.1 (fun _ => false) n) :: vals n (fun _ => false) Gs
    rw [e0, sw_false, vals_zero n x Gs (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)),
      md_of_lt (by decide : 0 < 6) (by decide : 0 < 6)]

/-- **Bottom-layer bound (any depth): no function T of the residues mod 6 of s weighted bottom sums
  Σ_j a_ij x_j computes MOD_5 on n ≥ (2s + 3^k) · 4 (s + 2^h) bits, s < 2 · 3^k, s < 4 · 2^h.** -/
theorem bottom_fan (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k h n : Nat) (T : List Nat → Bool)
    (hs3 : Gs.length < 2 * pw3 k) (hs2 : Gs.length < 4 * pw2 h)
    (hn : (2 * Gs.length + pw3 k) * (4 * (Gs.length + pw2 h)) ≤ n) :
    ¬ ∀ x : Nat → Bool, T (vals n x Gs) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0 := by
  intro hf
  match bottom_sep Gs k h (4 * (Gs.length + pw2 h)) n hs3 hs2 (Nat.le_refl _) hn with
  | ⟨x, hg, h5⟩ =>
    have e1 := hf x
    have e0 := hf (fun _ => false)
    rw [vals_zero n x Gs hg, e0, sw_false, md_of_lt (by decide : 0 < 5) (by decide : 0 < 5)] at e1
    exact h5 (Nat.eq_of_beq_eq_true e1.symm)

end LibAccBottomFan

#print axioms LibAccBottomFan.es_bin
#print axioms LibAccBottomFan.lin_bin
#print axioms LibAccBottomFan.pw2_pos
#print axioms LibAccBottomFan.md5_pw2
#print axioms LibAccBottomFan.sumE_lin
#print axioms LibAccBottomFan.sumE_es
#print axioms LibAccBottomFan.hd_fF
#print axioms LibAccBottomFan.hp_fF
#print axioms LibAccBottomFan.level2
#print axioms LibAccBottomFan.bottom_sep
#print axioms LibAccBottomFan.vals_zero
#print axioms LibAccBottomFan.bottom_fan
