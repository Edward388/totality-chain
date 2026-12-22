import lib.acc.AccTopGen
import lib.acc.AccNorTab
import lib.acc.AccDagAnd
import lib.acc.AccLayBound
/-
  lib/acc/AccTopAnd.lean — T46 shared library, P vs NP cell 5' (round 340, wall W53: target AND, arbitrary top set).
  General depth-2 MOD_6 formulas (bottom gates w · f(Σ a_j x_j mod 6), arbitrary top function F of the top sum mod 6)
  computing AND_n (ComputesGA). Restrict to x = ¬ trc n' (embB D β u): ones outside the chosen F_3 window blocks,
  ¬u_k on block k. Each input form becomes A_1 − (block sum) (md6_not), so the gates become gates on the block input
  (gNL, gs_not), the blocks are zero-sum mod 3 (AccGenMain windows), AccGenBlocks.gs_G gives a MOD_6 ∘ MOD_2 formula
  with the same top F, and AND(x) = NOR_m(u) because every block is nonempty (andB_sw, beq_fib; block sizes
  ≢ 0 mod 5). Its table is NOR (nor_tab), so 2^m − 1 ≤ |topL| (AccNorTab.nor_rank): topand_exp — with s < 2 · 3^k and
  n ≥ (2s + 3^k) · 4T, 2^T ≤ 1 + 4 (1 + (s+1) + (s+1)^2); hence s = Ω(n / log n) for AND.
    md6_not, gN, gNL, len_gNL, gA_gNL, gs_not, andB_sw, beq_fib, ComputesGA, ComputesTN, nor_tab, restrictGA,
    blocks_lbGA, mixed_EGA, mixed_winGA, topand_main, topand_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccTopAnd
open LibMod
open LibAccMod2Affine (sw)
open Found.Pnp2466 (sumChi)
open LibAccFormTab (ev tab_ext gsum v len_map)
open LibAccBlocks (embB fibN swB)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc alvE cls_pig)
open LibAccGenBlocks (gsG okG3 trG csum gs_G add6)
open LibAccGenWin (gA okG3_of)
open LibAccGenMain (Ew win3 h0_main)
open LibAccTopTab (topL top_ev top_val len_top)
open LibAccNorTab (norT ev_nor nor_rank)
open LibAccDagAnd (andB sw_not)
open LibAccLayBound (pw2_mono)
open LibAccLucasT (pw3)
open LibAccMixedMain (pw3_pos)
open LibAccMixedExp (pw2)

abbrev BG := Prod Nat (Prod (Nat → Nat) (Nat → Nat))

theorem md6_not (a : Nat → Nat) (z : Nat → Bool) (n : Nat) :
    md 6 (sw a (fun j => !z j) n) = md 6 (sw a (fun _ => true) n + 5 * md 6 (sw a z n)) := by
  rw [← sw_not a z n]
  generalize sw a (fun j => !z j) n = T
  generalize sw a z n = S
  have e : S + 5 * md 6 S = 0 + 6 * (md 6 S + dv 6 S) := by
    have hs := spec 6 S
    generalize md 6 S = r at hs ⊢
    generalize dv 6 S = q at hs ⊢
    rw [hs]
    lib_nat
  rw [Nat.add_assoc, add6 T (S + 5 * md 6 S) T 0 rfl (by rw [e, md_add_mul (by decide : 0 < 6)]), Nat.add_zero]

/-- the gate seen on the complemented input. -/
def gN (n : Nat) (g : BG) : BG := (g.1, (g.2.1, fun r => g.2.2 (md 6 (sw g.2.1 (fun _ => true) n + 5 * r))))

def gNL (n : Nat) : List BG → List BG
  | [] => []
  | g :: Gs => gN n g :: gNL n Gs

theorem len_gNL (n : Nat) : ∀ Gs : List BG, (gNL n Gs).length = Gs.length
  | [] => rfl
  | _ :: Gs => by show (gNL n Gs).length + 1 = Gs.length + 1; rw [len_gNL n Gs]

theorem gA_gNL (n : Nat) : ∀ (Gs : List BG) (i : Nat), gA (gNL n Gs) i = gA Gs i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Gs, i + 1 => gA_gNL n Gs i

theorem gs_not (n n' : Nat) (h : n' ≤ n) (z : Nat → Bool) :
    ∀ Gs : List BG, gsG n (fun j => !trc n' z j) Gs = gsG n' z (gNL n Gs)
  | [] => rfl
  | g :: Gs => by
    show g.1 * g.2.2 (md 6 (sw g.2.1 (fun j => !trc n' z j) n)) + gsG n (fun j => !trc n' z j) Gs
      = g.1 * g.2.2 (md 6 (sw g.2.1 (fun _ => true) n + 5 * md 6 (sw g.2.1 z n'))) + gsG n' z (gNL n Gs)
    rw [md6_not, sw_trunc _ z n' n h, gs_not n n' h z Gs]

theorem andB_sw (z : Nat → Bool) : ∀ n, andB (fun j => !z j) n = Nat.beq (sw (fun _ => 1) z n) 0
  | 0 => rfl
  | n + 1 => by
    show (andB (fun j => !z j) n && !z n) = Nat.beq (sw (fun _ => 1) z n + cond (z n) 1 0) 0
    rw [andB_sw z n]
    cases z n
    · show (Nat.beq (sw (fun _ => 1) z n) 0 && true) = Nat.beq (sw (fun _ => 1) z n + 0) 0
      rw [Nat.add_zero]; cases Nat.beq (sw (fun _ => 1) z n) 0 <;> rfl
    · show (Nat.beq (sw (fun _ => 1) z n) 0 && false) = Nat.beq (sw (fun _ => 1) z n + 1) 0
      cases Nat.beq (sw (fun _ => 1) z n) 0 <;> rfl

theorem beq_fib (f : Nat → Nat) (u : Nat → Bool) : ∀ m, (∀ k, k < m → f k ≠ 0) →
    Nat.beq (sw f u m) 0 = Nat.beq (sw (fun _ => 1) u m) 0
  | 0, _ => rfl
  | m + 1, h => by
    show Nat.beq (sw f u m + cond (u m) (f m) 0) 0 = Nat.beq (sw (fun _ => 1) u m + cond (u m) 1 0) 0
    cases u m
    · show Nat.beq (sw f u m + 0) 0 = Nat.beq (sw (fun _ => 1) u m + 0) 0
      rw [Nat.add_zero, Nat.add_zero]
      exact beq_fib f u m (fun k hk => h k (Nat.lt_succ_of_lt hk))
    · show Nat.beq (sw f u m + f m) 0 = Nat.beq (sw (fun _ => 1) u m + 1) 0
      have hm := h m (Nat.lt_succ_self m)
      generalize f m = d at hm
      match d, hm with
      | 0, hd => exact absurd rfl hd
      | d + 1, _ => rfl

def ComputesGA (n : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List BG) : Prop :=
  ∀ x : Nat → Bool, F (md 6 (w0 + gsG n x Gs)) = andB x n

def ComputesTN (m : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) : Prop :=
  ∀ u : Nat → Bool, F (md 6 (v m w0 Gs u)) = Nat.beq (sw (fun _ => 1) u m) 0

theorem nor_tab (m : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (hf : ComputesTN m F w0 Gs) :
    norT m = sumChi m (topL F w0 Gs) :=
  tab_ext m _ _ (fun u => by rw [ev_nor, top_ev, ← top_val, hf u])

/-- **Block restriction for AND: a MOD_6 ∘ MOD_2 formula computing NOR on the block variables.** -/
theorem restrictGA (D : Nat → Bool) (bm : Nat → Nat) (n' n m c w0 : Nat) (F : Nat → Bool) (Gs : List BG)
    (hnn : n' ≤ n) (hb : ∀ j, j < n' → D j = true → bm j < m) (hok : okG3 D bm n' m (gNL n Gs))
    (hc1 : 0 < c) (sz : ∀ k, k < m → md 5 (fibN D bm (fun _ => 1) n' k) = c)
    (hf : ComputesGA n F w0 Gs) : ComputesTN m F (w0 + csum (gNL n Gs)) ((gNL n Gs).map (trG D bm n')) := by
  intro u
  have hnz : ∀ k, k < m → fibN D bm (fun _ => 1) n' k ≠ 0 := by
    intro k hk e
    have q := sz k hk
    rw [e] at q
    exact absurd q.symm (Nat.ne_of_gt hc1)
  have r := hf (fun j => !trc n' (embB D bm u) j)
  rw [gs_not n n' hnn, andB_sw, sw_trunc _ _ n' n hnn, swB D bm (fun _ => 1) u m n' hb, beq_fib _ u m hnz] at r
  have e6 : md 6 (w0 + csum (gNL n Gs) + gsum m u ((gNL n Gs).map (trG D bm n')))
      = md 6 (w0 + gsG n' (embB D bm u) (gNL n Gs)) := by
    rw [Nat.add_assoc]
    exact (add6 _ _ _ _ rfl (gs_G D bm n' m hb u (gNL n Gs) hok)).symm
  show F (md 6 (w0 + csum (gNL n Gs) + gsum m u ((gNL n Gs).map (trG D bm n')))) = _
  rw [e6]
  exact r

theorem blocks_lbGA (D : Nat → Bool) (bm : Nat → Nat) (n' n m c w0 : Nat) (F : Nat → Bool) (Gs : List BG)
    (hnn : n' ≤ n) (hb : ∀ j, j < n' → D j = true → bm j < m) (hok : okG3 D bm n' m (gNL n Gs))
    (hc1 : 0 < c) (sz : ∀ k, k < m → md 5 (fibN D bm (fun _ => 1) n' k) = c)
    (hf : ComputesGA n F w0 Gs) :
    pw2 m ≤ 1 + 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) := by
  have q := nor_rank m _ (nor_tab m F _ _ (restrictGA D bm n' n m c w0 F Gs hnn hb hok hc1 sz hf)).symm
  rw [len_top, len_map, len_gNL] at q
  exact q

theorem mixed_EGA (Gs : List BG) (L W n w0 c : Nat) (F : Nat → Bool) (E : Nat → Bool) (hL : 0 < L)
    (hc1 : 0 < c) (hc2 : c < 5) (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (hLW : L * W ≤ n) (hf : ComputesGA n F w0 Gs) :
    pw2 (cntA (alvE L E c) W) ≤ 1 + 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) := by
  refine blocks_lbGA (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) (L * W) n _ c w0 F Gs
    hLW ?_ ?_ hc1 ?_ hf
  · intro j hj hd
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · refine okG3_of _ _ _ _ (gNL n Gs) (fun i hi k _ => ?_)
    rw [gA_gNL]
    rw [len_gNL] at hi
    exact fib_md3 _ _ _ _ W (fun w _ => h3 w i hi) k
  · intro k hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

theorem mixed_winGA (Gs : List BG) (L W n w0 T : Nat) (F : Nat → Bool) (E : Nat → Bool) (hL : 0 < L)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * T ≤ W) (hLW : L * W ≤ n)
    (hf : ComputesGA n F w0 Gs) : pw2 T ≤ 1 + 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) :=
  match cls_pig L E h0 W T hW with
  | ⟨c, hc1, hc2, hT⟩ => Nat.le_trans (pw2_mono _ _ hT) (mixed_EGA Gs L W n w0 c F E hL hc1 hc2 h3 hLW hf)

theorem topand_main (Gs : List BG) (k W n w0 T : Nat) (F : Nat → Bool) (hs : Gs.length < 2 * pw3 k)
    (hW : 4 * T ≤ W) (hLW : (2 * Gs.length + pw3 k) * W ≤ n) (hf : ComputesGA n F w0 Gs) :
    pw2 T ≤ 1 + 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) :=
  mixed_winGA Gs (2 * Gs.length + pw3 k) W n w0 T F (Ew Gs k) (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _))
    (fun w i hi => win3 Gs k w i hi) (fun w => h0_main Gs k hs w) hW hLW hf

/-- **AND lower bound for depth-2 MOD_6 formulas with general bottom gates and an arbitrary top function:
  s < 2 · 3^k and n ≥ (2s + 3^k) · 4T give 2^T ≤ 1 + 4 (1 + (s+1) + (s+1)^2), so s = Ω(n / log n).** -/
theorem topand_exp (Gs : List BG) (k n w0 T : Nat) (F : Nat → Bool) (hs : Gs.length < 2 * pw3 k)
    (hn : (2 * Gs.length + pw3 k) * (4 * T) ≤ n) (hf : ComputesGA n F w0 Gs) :
    pw2 T ≤ 1 + 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) :=
  topand_main Gs k (4 * T) n w0 T F hs (Nat.le_refl _) hn hf

end LibAccTopAnd

#print axioms LibAccTopAnd.md6_not
#print axioms LibAccTopAnd.len_gNL
#print axioms LibAccTopAnd.gA_gNL
#print axioms LibAccTopAnd.gs_not
#print axioms LibAccTopAnd.andB_sw
#print axioms LibAccTopAnd.beq_fib
#print axioms LibAccTopAnd.nor_tab
#print axioms LibAccTopAnd.restrictGA
#print axioms LibAccTopAnd.blocks_lbGA
#print axioms LibAccTopAnd.mixed_EGA
#print axioms LibAccTopAnd.mixed_winGA
#print axioms LibAccTopAnd.topand_main
#print axioms LibAccTopAnd.topand_exp
