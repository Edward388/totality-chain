import lib.acc.AccGenMain
import lib.acc.AccTopTab
/-
  lib/acc/AccTopGen.lean — T46 shared library, P vs NP cell 5' (round 327, walls W53 / W55 in depth 2 for MOD_5).
  General depth-2 MOD_6 formulas with arbitrary bottom gates f(Σ a_j x_j mod 6) and an arbitrary top function
  F : Z_6 → Bool (ComputesGT). Block restriction gives a MOD_6 ∘ MOD_2 formula with the same top F (restrictGT,
  AccGenBlocks.gs_G), AccTopTab.top_lb bounds it (blocks_lbGT), truncation and windows as in AccGenWin
  (computes_restrictGT, mixed_EGT, mixed_winGT), the Chevalley–Warning / Lucas windows of AccGenMain (win3, h0_main)
  plug in (topgen_main), and topgen_exp: on n ≥ (2s + 3^k) · 4 (2b + 8) bits with s < 2 · 3^k,
  2^(b+1) ≤ 4 (1 + (s+1) + (s+1)^2) + 1, so s = Ω(n / log n).
    ComputesGT, KK, chT, restrictGT, blocks_lbGT, gsGT_trunc, computes_restrictGT, mixed_EGT, mixed_winGT,
    topgen_main, chT_exp, topgen_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccTopGen
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind gsum len_map)
open LibAccBlocks (embB fibN swB md5_sw md5_c)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc pfx alvE cls_pig)
open LibAccGenBlocks (gsG okG3 trG csum gs_G add6)
open LibAccGenWin (gsG_trunc gA okG3_of)
open LibAccGenMain (Ew win3 h0_main)
open LibAccTopTab (ComputesT top_lb)
open LibAccWalshCount5 (ch)
open LibAccLucasT (pw3)
open LibAccMixedMain (pw3_pos)
open LibAccMixedExp (pw2 pw2_le ch_lb)

/-- general bottom gates, top function F. -/
def ComputesGT (n : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) : Prop :=
  ∀ x : Nat → Bool, F (md 6 (w0 + gsG n x Gs)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

def KK (s : Nat) : Nat := 4 * (1 + (s + 1) + (s + 1) * (s + 1)) + 1

def chT (n b K : Nat) : Prop := ch n (b + 1) ≤ K ∨ ch n (b + 1 + 1) ≤ K ∨ ch n (b + 2 + 1) ≤ K ∨ ch n (b + 3 + 1) ≤ K

theorem restrictGT (D : Nat → Bool) (bm : Nat → Nat) (n m c w0 : Nat) (F : Nat → Bool)
    (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))
    (hb : ∀ j, j < n → D j = true → bm j < m) (hok : okG3 D bm n m Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < m → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesGT n F w0 Gs) : ComputesT m F (w0 + csum Gs) (Gs.map (trG D bm n)) := by
  intro y
  have r := hf (embB D bm y)
  have e6 : md 6 (w0 + csum Gs + gsum m y (Gs.map (trG D bm n))) = md 6 (w0 + gsG n (embB D bm y) Gs) := by
    rw [Nat.add_assoc]
    exact (add6 _ _ _ _ rfl (gs_G D bm n m hb y Gs hok)).symm
  show F (md 6 (w0 + csum Gs + gsum m y (Gs.map (trG D bm n)))) = _
  rw [e6, ← md5_c c _ hc1 hc2, ← md5_sw _ c y m sz, ← swB D bm (fun _ => 1) y m n hb]
  exact r

theorem blocks_lbGT (D : Nat → Bool) (bm : Nat → Nat) (n a b c w0 : Nat) (F : Nat → Bool)
    (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))
    (hb : ∀ j, j < n → D j = true → bm j < a + 2 + b + 4) (hok : okG3 D bm n (a + 2 + b + 4) Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < a + 2 + b + 4 → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesGT n F w0 Gs) : chT (a + 2 + b + 4) b (KK Gs.length) := by
  have r := top_lb (a + 2) b (w0 + csum Gs) F (Gs.map (trG D bm n)) (restrictGT D bm n _ c w0 F Gs hb hok hc1 hc2 sz hf)
  rw [len_map] at r
  exact r

theorem computes_restrictGT (n n' w0 : Nat) (F : Nat → Bool) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))
    (h : n' ≤ n) (hf : ComputesGT n F w0 Gs) : ComputesGT n' F w0 Gs := by
  intro x
  have r := hf (trc n' x)
  show F (md 6 (w0 + gsG n' x Gs)) = Nat.beq (md 5 (sw (fun _ => 1) x n')) 0
  rw [← gsG_trunc x n' n h, ← sw_trunc (fun _ => 1) x n' n h]
  exact r

theorem mixed_EGT (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L W w0 a b c : Nat) (F : Nat → Bool)
    (E : Nat → Bool) (hL : 0 < L) (hc1 : 0 < c) (hc2 : c < 5)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (hm : cntA (alvE L E c) W = a + 2 + b + 4) (hf : ComputesGT (L * W) F w0 Gs) : chT (a + 2 + b + 4) b (KK Gs.length) := by
  refine blocks_lbGT (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) _ a b c w0 F Gs ?_ ?_
    hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · exact okG3_of _ _ _ _ Gs (fun i hi k _ => fib_md3 _ _ _ _ W (fun w _ => h3 w i hi) k)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

theorem mixed_winGT (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (L W w0 a b : Nat) (F : Nat → Bool)
    (E : Nat → Bool) (hL : 0 < L)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesGT (L * W) F w0 Gs) : chT (a + 2 + b + 4) b (KK Gs.length) :=
  match cls_pig L E h0 W _ hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match pfx (alvE L E c) W _ hT with
    | ⟨W', hW', hc⟩ =>
      mixed_EGT Gs L W' w0 a b c F E hL hc1 hc2 h3 hc
        (computes_restrictGT (L * W) (L * W') w0 F Gs (Nat.mul_le_mul_left L hW') hf)

/-- **General depth-2 MOD_6 formulas (arbitrary bottom gates, arbitrary top function) computing MOD_5.** -/
theorem topgen_main (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k W w0 a b : Nat) (F : Nat → Bool)
    (hs : Gs.length < 2 * pw3 k) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesGT ((2 * Gs.length + pw3 k) * W) F w0 Gs) : chT (a + 2 + b + 4) b (KK Gs.length) :=
  mixed_winGT Gs (2 * Gs.length + pw3 k) W w0 a b F (Ew Gs k) (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _))
    (fun w i hi => win3 Gs k w i hi) (fun w => h0_main Gs k hs w) hW hf

theorem chT_exp (b K : Nat) (h : chT (b + 2 + 2 + b + 4) b K) : pw2 (b + 1) ≤ K := by
  match h with
  | .inl h1 =>
    have l := ch_lb (b + 1) 6
    rw [show b + 1 + (b + 1) + 6 = b + 2 + 2 + b + 4 by lib_nat] at l
    exact Nat.le_trans l h1
  | .inr (.inl h2) =>
    have l := ch_lb (b + 1 + 1) 4
    rw [show b + 1 + 1 + (b + 1 + 1) + 4 = b + 2 + 2 + b + 4 by lib_nat] at l
    exact Nat.le_trans (Nat.le_trans (pw2_le (b + 1) 1) l) h2
  | .inr (.inr (.inl h3)) =>
    have l := ch_lb (b + 2 + 1) 2
    rw [show b + 2 + 1 + (b + 2 + 1) + 2 = b + 2 + 2 + b + 4 by lib_nat] at l
    have m := pw2_le (b + 1) 2
    rw [show b + 1 + 2 = b + 2 + 1 by lib_nat] at m
    exact Nat.le_trans (Nat.le_trans m l) h3
  | .inr (.inr (.inr h4)) =>
    have l := ch_lb (b + 3 + 1) 0
    rw [show b + 3 + 1 + (b + 3 + 1) + 0 = b + 2 + 2 + b + 4 by lib_nat] at l
    have m := pw2_le (b + 1) 3
    rw [show b + 1 + 3 = b + 3 + 1 by lib_nat] at m
    exact Nat.le_trans (Nat.le_trans m l) h4

/-- **Main exponential bound (cell 5', walls W53/W55, target MOD_5): a depth-2 MOD_6 formula with s < 2 · 3^k
  arbitrary bottom gates f(Σ a_j x_j mod 6) and an arbitrary top function F : Z_6 → Bool computing MOD_5 on
  n ≥ (2s + 3^k) · 4 (2b + 8) bits satisfies 2^(b+1) ≤ 4 (1 + (s+1) + (s+1)^2) + 1.** -/
theorem topgen_exp (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) (k n b w0 : Nat) (F : Nat → Bool)
    (hs : Gs.length < 2 * pw3 k) (hn : (2 * Gs.length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesGT n F w0 Gs) : pw2 (b + 1) ≤ KK Gs.length :=
  chT_exp b (KK Gs.length)
    (topgen_main Gs k (4 * (b + 2 + 2 + b + 4)) w0 (b + 2) b F hs (Nat.le_refl _)
      (computes_restrictGT n _ w0 F Gs hn hf))

end LibAccTopGen

#print axioms LibAccTopGen.restrictGT
#print axioms LibAccTopGen.blocks_lbGT
#print axioms LibAccTopGen.computes_restrictGT
#print axioms LibAccTopGen.mixed_EGT
#print axioms LibAccTopGen.mixed_winGT
#print axioms LibAccTopGen.topgen_main
#print axioms LibAccTopGen.chT_exp
#print axioms LibAccTopGen.topgen_exp
