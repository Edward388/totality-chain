import lib.acc.AccMixedCW
/-
  lib/acc/AccMixedWin.lean — T46 shared library, P vs NP cell 5' (round 317, walls W50 / W50a). Generic window
  blocks for mixed depth-2 MOD_6 formulas computing MOD_5. Any window selector E (windows of length L) such that every
  gate set meets every window block in a multiple of 3 gives the block bound (mixed_E). If moreover no window block has
  size ≡ 0 (mod 5), the four nonzero size classes are pigeonholed (cls_pig), a pfx of the windows with exactly
  a + b + 6 alive windows is cut out (pfx), the formula is restricted to that pfx (computes_restrict), and
  mixed_win: 4 (a + b + 6) windows give C(a + b + 6, b + i) ≤ (s + 1)^2 + 1. This is the plug for the W50a lemma
  (zero-sum blocks of nonzero size class).
    trc, ble_t, ble_f, sw_tr_le, sw_tr_add, sw_trunc, gs_trunc, computes_restrict, pfx, alvE, cls_one, cls_tot,
    cls_zero, cls_pig, mixed_E, mixed_win
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixedWin
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind ch5)
open LibAccTriple (gv gsM vM ComputesM)
open LibAccBlocks (fibN okB blocks_lb)
open LibAccCompress (cntA cntA_succ winS fib_md3 fib_md5 beta_lt)
open LibAccMixedCW (gS okK okB_of)

/-- x cut off at n'. -/
def trc (n' : Nat) (x : Nat → Bool) (j : Nat) : Bool := cond (Nat.ble (j + 1) n') (x j) false

theorem ble_t (j n' : Nat) (h : j < n') : Nat.ble (j + 1) n' = true := Nat.ble_eq_true_of_le h

theorem ble_f (j n' : Nat) (h : n' ≤ j) : Nat.ble (j + 1) n' = false := by
  cases e : Nat.ble (j + 1) n'
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_gt (Nat.lt_succ_of_le h))

theorem sw_tr_le (a : Nat → Nat) (x : Nat → Bool) (n' : Nat) : ∀ n, n ≤ n' → sw a (trc n' x) n = sw a x n
  | 0, _ => rfl
  | n + 1, h => by
    show sw a (trc n' x) n + cond (cond (Nat.ble (n + 1) n') (x n) false) (a n) 0 = sw a x n + cond (x n) (a n) 0
    rw [sw_tr_le a x n' n (Nat.le_of_succ_le h), ble_t n n' h]; rfl

theorem sw_tr_add (a : Nat → Nat) (x : Nat → Bool) (n' : Nat) : ∀ k, sw a (trc n' x) (n' + k) = sw a x n'
  | 0 => sw_tr_le a x n' n' (Nat.le_refl n')
  | k + 1 => by
    show sw a (trc n' x) (n' + k) + cond (cond (Nat.ble (n' + k + 1) n') (x (n' + k)) false) (a (n' + k)) 0 = sw a x n'
    rw [sw_tr_add a x n' k, ble_f (n' + k) n' (Nat.le_add_right n' k)]; rfl

theorem sw_trunc (a : Nat → Nat) (x : Nat → Bool) (n' n : Nat) (h : n' ≤ n) : sw a (trc n' x) n = sw a x n' := by
  match Nat.le.dest h with
  | ⟨k, hk⟩ => rw [← hk]; exact sw_tr_add a x n' k

theorem gs_trunc (x : Nat → Bool) (n' n : Nat) (h : n' ≤ n) :
    ∀ Gs : List (Prod Nat (Prod Nat (Nat → Bool))), gsM n (trc n' x) Gs = gsM n' x Gs
  | [] => rfl
  | g :: Gs => by
    show g.1 * gv g.2.1 (sw (ind g.2.2) (trc n' x) n) + gsM n (trc n' x) Gs = g.1 * gv g.2.1 (sw (ind g.2.2) x n') + gsM n' x Gs
    rw [sw_trunc _ x n' n h, gs_trunc x n' n h Gs]

/-- **A formula computing MOD_5 on n bits computes MOD_5 on any n' ≤ n bits (extra inputs 0).** -/
theorem computes_restrict (n n' w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (h : n' ≤ n)
    (hf : ComputesM n w0 Gs) : ComputesM n' w0 Gs := by
  intro x
  have r := hf (trc n' x)
  show Nat.beq (md 6 (w0 + gsM n' x Gs)) 0 = Nat.beq (md 5 (sw (fun _ => 1) x n')) 0
  rw [← gs_trunc x n' n h, ← sw_trunc (fun _ => 1) x n' n h]
  exact r

theorem pfx (al : Nat → Bool) : ∀ W t, t ≤ cntA al W → ∃ W', W' ≤ W ∧ cntA al W' = t
  | 0, t, h => ⟨0, Nat.le_refl 0, (Nat.le_antisymm h (Nat.zero_le t)).symm⟩
  | W + 1, t, h => by
    match Nat.lt_or_ge (cntA al W) t with
    | .inl hl =>
      refine ⟨W + 1, Nat.le_refl _, Nat.le_antisymm ?_ h⟩
      rw [cntA_succ]
      have : cntA al W + cond (al W) 1 0 ≤ cntA al W + 1 := Nat.add_le_add_left (by cases al W <;> decide) _
      exact Nat.le_trans this hl
    | .inr hg =>
      match pfx al W t hg with
      | ⟨W', h1, h2⟩ => exact ⟨W', Nat.le_succ_of_le h1, h2⟩

def alvE (L : Nat) (E : Nat → Bool) (c w : Nat) : Bool := Nat.beq (md 5 (winS L E (fun _ => 1) w)) c

theorem cls_one (z : Nat) : cond (Nat.beq (md 5 z) 0) 1 0 + cond (Nat.beq (md 5 z) 1) 1 0 + cond (Nat.beq (md 5 z) 2) 1 0
    + cond (Nat.beq (md 5 z) 3) 1 0 + cond (Nat.beq (md 5 z) 4) 1 0 = 1 := by
  have hl := md_lt (by decide : 0 < 5) z
  generalize md 5 z = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

theorem cls_tot (L : Nat) (E : Nat → Bool) : ∀ W, cntA (alvE L E 0) W + cntA (alvE L E 1) W + cntA (alvE L E 2) W
    + cntA (alvE L E 3) W + cntA (alvE L E 4) W = W
  | 0 => rfl
  | W + 1 => by
    rw [cntA_succ, cntA_succ, cntA_succ, cntA_succ, cntA_succ]
    have e := cls_one (winS L E (fun _ => 1) W)
    have i := cls_tot L E W
    show cntA (alvE L E 0) W + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 0) 1 0
      + (cntA (alvE L E 1) W + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 1) 1 0)
      + (cntA (alvE L E 2) W + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 2) 1 0)
      + (cntA (alvE L E 3) W + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 3) 1 0)
      + (cntA (alvE L E 4) W + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 4) 1 0) = W + 1
    revert e i
    generalize cntA (alvE L E 0) W = A0; generalize cntA (alvE L E 1) W = A1; generalize cntA (alvE L E 2) W = A2
    generalize cntA (alvE L E 3) W = A3; generalize cntA (alvE L E 4) W = A4
    generalize cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 0) 1 0 = B0
    generalize cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 1) 1 0 = B1
    generalize cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 2) 1 0 = B2
    generalize cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 3) 1 0 = B3
    generalize cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 4) 1 0 = B4
    intro e i
    rw [← e, ← i]; lib_nat

theorem cls_zero (L : Nat) (E : Nat → Bool) (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) :
    ∀ W, cntA (alvE L E 0) W = 0
  | 0 => rfl
  | W + 1 => by
    rw [cntA_succ, cls_zero L E h0 W]
    show 0 + cond (Nat.beq (md 5 (winS L E (fun _ => 1) W)) 0) 1 0 = 0
    cases e : Nat.beq (md 5 (winS L E (fun _ => 1) W)) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) (h0 W)

/-- **Pigeonhole over the four nonzero classes.** -/
theorem cls_pig (L : Nat) (E : Nat → Bool) (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (W T : Nat)
    (hW : 4 * T ≤ W) : ∃ c, 0 < c ∧ c < 5 ∧ T ≤ cntA (alvE L E c) W := by
  have tot := cls_tot L E W
  rw [cls_zero L E h0 W, Nat.zero_add] at tot
  match Nat.lt_or_ge (cntA (alvE L E 1) W) T with
  | .inr h => exact ⟨1, by decide, by decide, h⟩
  | .inl h1 =>
  match Nat.lt_or_ge (cntA (alvE L E 2) W) T with
  | .inr h => exact ⟨2, by decide, by decide, h⟩
  | .inl h2 =>
  match Nat.lt_or_ge (cntA (alvE L E 3) W) T with
  | .inr h => exact ⟨3, by decide, by decide, h⟩
  | .inl h3 =>
  match Nat.lt_or_ge (cntA (alvE L E 4) W) T with
  | .inr h => exact ⟨4, by decide, by decide, h⟩
  | .inl h4 =>
    have s := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add h1 h2) h3) h4
    rw [tot, show T + T + T + T = 4 * T by lib_nat] at s
    exact absurd hW (Nat.not_le_of_gt s)

/-- **Generic window blocks give the block bound.** -/
theorem mixed_E (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L W w0 a b c : Nat) (E : Nat → Bool) (hL : 0 < L)
    (hc1 : 0 < c) (hc2 : c < 5) (hk : okK Gs)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (ind (gS Gs i)) w) = 0)
    (hm : cntA (alvE L E c) W = a + 2 + b + 4) (hf : ComputesM (L * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  refine blocks_lb (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) _ a b c w0 Gs ?_ ?_ hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · exact okB_of _ _ _ _ (fun S => ∀ w, md 3 (winS L E (ind S) w) = 0)
      (fun S hS k _ => fib_md3 _ _ _ _ W (fun w _ => hS w) k) Gs hk (fun i hi w => h3 w i hi)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

/-- **Window blocks of nonzero size class: 4 (a + b + 6) windows give C(a + b + 6, b + i) ≤ (s + 1)^2 + 1.** -/
theorem mixed_win (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (L W w0 a b : Nat) (E : Nat → Bool) (hL : 0 < L)
    (hk : okK Gs) (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (ind (gS Gs i)) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesM (L * W) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) :=
  match cls_pig L E h0 W _ hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match pfx (alvE L E c) W _ hT with
    | ⟨W', hW', hc⟩ =>
      mixed_E Gs L W' w0 a b c E hL hc1 hc2 hk h3 hc
        (computes_restrict (L * W) (L * W') w0 Gs (Nat.mul_le_mul_left L hW') hf)

end LibAccMixedWin

#print axioms LibAccMixedWin.ble_t
#print axioms LibAccMixedWin.ble_f
#print axioms LibAccMixedWin.sw_tr_le
#print axioms LibAccMixedWin.sw_tr_add
#print axioms LibAccMixedWin.sw_trunc
#print axioms LibAccMixedWin.gs_trunc
#print axioms LibAccMixedWin.computes_restrict
#print axioms LibAccMixedWin.pfx
#print axioms LibAccMixedWin.cls_one
#print axioms LibAccMixedWin.cls_tot
#print axioms LibAccMixedWin.cls_zero
#print axioms LibAccMixedWin.cls_pig
#print axioms LibAccMixedWin.mixed_E
#print axioms LibAccMixedWin.mixed_win
