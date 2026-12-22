import lib.acc.AccBlocks
/-
  lib/acc/AccCompress.lean — T46 shared library, P vs NP cell 5' (round 315, walls W50 / W50a). Compressed block
  numbering for the block restriction of AccBlocks. Elements are cut into W windows of length L (element L·w + i);
  al marks the alive windows, which are numbered by rank cntA al w = #{w' < w alive}. With D j = al (j / L) && E j and
  β j = cntA al (j / L), the block count fibN D β a (L·W) k is the sum of the window sums winS over alive windows of
  rank k (fib_win). Each rank k < cntA al W is hit exactly once (hit_one), so the block properties "≡ 0 mod 3" and
  "≡ c mod 5" pass from windows to blocks (fib_md3, fib_md5).
    cntA, hitS, cntA_succ, hit_ge, hit_md3, hit_md5, dvL, fib_shift, winS, sw_gate, sw_congr2, fib_step, fib_win,
    beta_lt, fib_md3, fib_md5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCompress
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (fibN)

/-- number of alive windows below w. -/
def cntA (al : Nat → Bool) (w : Nat) : Nat := sw (fun _ => 1) al w

/-- Σ_{w < W, al w, cntA w = k} g w. -/
def hitS (al : Nat → Bool) (g : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 => hitS al g k W + cond (al W && Nat.beq (cntA al W) k) (g W) 0

theorem cntA_succ (al : Nat → Bool) (W : Nat) : cntA al (W + 1) = cntA al W + cond (al W) 1 0 := rfl

theorem hit_ge (al : Nat → Bool) (g : Nat → Nat) (k : Nat) : ∀ W, cntA al W ≤ k → hitS al g k W = 0
  | 0, _ => rfl
  | W + 1, h => by
    show hitS al g k W + cond (al W && Nat.beq (cntA al W) k) (g W) 0 = 0
    rw [cntA_succ] at h
    cases ha : al W
    · rw [ha] at h; rw [hit_ge al g k W h]; rfl
    · rw [ha] at h
      have hl : cntA al W < k := h
      rw [hit_ge al g k W (Nat.le_of_lt hl), LibAccMod2Affine.beq_ne (Nat.ne_of_lt hl)]; rfl

theorem hit_md3 (al : Nat → Bool) (g : Nat → Nat) (k : Nat) (hg : ∀ w, al w = true → md 3 (g w) = 0) :
    ∀ W, md 3 (hitS al g k W) = 0
  | 0 => rfl
  | W + 1 => by
    show md 3 (hitS al g k W + cond (al W && Nat.beq (cntA al W) k) (g W) 0) = 0
    rw [md_add (by decide : 0 < 3), hit_md3 al g k hg W]
    cases ha : al W
    · rfl
    · show md 3 (0 + md 3 (cond (Nat.beq (cntA al W) k) (g W) 0)) = 0
      cases Nat.beq (cntA al W) k
      · rfl
      · show md 3 (0 + md 3 (g W)) = 0
        rw [hg W ha]; rfl

theorem hit_md5 (al : Nat → Bool) (g : Nat → Nat) (c k : Nat) (hc : c < 5) (hg : ∀ w, al w = true → md 5 (g w) = c) :
    ∀ W, k < cntA al W → md 5 (hitS al g k W) = c
  | 0, h => absurd h (Nat.not_lt_zero k)
  | W + 1, h => by
    show md 5 (hitS al g k W + cond (al W && Nat.beq (cntA al W) k) (g W) 0) = c
    rw [cntA_succ] at h
    match Nat.lt_or_ge k (cntA al W) with
    | .inl hl =>
      rw [md_add (by decide : 0 < 5), hit_md5 al g c k hc hg W hl, LibAccMod2Affine.beq_ne (Nat.ne_of_gt hl)]
      cases al W
      · show md 5 (c + md 5 0) = c; exact md_of_lt (by decide : 0 < 5) hc
      · show md 5 (c + md 5 0) = c; exact md_of_lt (by decide : 0 < 5) hc
    | .inr hg' =>
      rw [hit_ge al g k W hg', Nat.zero_add]
      cases ha : al W
      · rw [ha] at h; exact absurd h (Nat.not_lt_of_ge hg')
      · rw [ha] at h
        have e : cntA al W = k := Nat.le_antisymm hg' (Nat.le_of_lt_succ (show k < cntA al W + 1 from h))
        rw [e, LibMod.beq_self]
        exact hg W ha

theorem dvL (L w i : Nat) (hi : i < L) : dv L (L * w + i) = w := (md_unique hi rfl).2

theorem fib_shift (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (k N : Nat) :
    ∀ i, fibN D β a (N + i) k = fibN D β a N k + sw (fun t => a (N + t)) (fun t => D (N + t) && Nat.beq (β (N + t)) k) i
  | 0 => (Nat.add_zero _).symm
  | i + 1 => by
    show fibN D β a (N + i) k + cond (D (N + i) && Nat.beq (β (N + i)) k) (a (N + i)) 0
      = fibN D β a N k + (sw (fun t => a (N + t)) (fun t => D (N + t) && Nat.beq (β (N + t)) k) i
        + cond (D (N + i) && Nat.beq (β (N + i)) k) (a (N + i)) 0)
    rw [fib_shift D β a k N i, Nat.add_assoc]

/-- window sum of a over the selected elements E of window w. -/
def winS (L : Nat) (E : Nat → Bool) (a : Nat → Nat) (w : Nat) : Nat := sw (fun t => a (L * w + t)) (fun t => E (L * w + t)) L

theorem sw_gate (L : Nat) (b : Bool) (a : Nat → Nat) (x : Nat → Bool) :
    ∀ i, sw a (fun t => b && x t) i = cond b (sw a x i) 0
  | 0 => by cases b <;> rfl
  | i + 1 => by
    show sw a (fun t => b && x t) i + cond (b && x i) (a i) 0 = cond b (sw a x i + cond (x i) (a i) 0) 0
    rw [sw_gate L b a x i]
    cases b
    · rfl
    · rfl

theorem sw_congr2 (a : Nat → Nat) (x y : Nat → Bool) : ∀ i, (∀ t, t < i → x t = y t) → sw a x i = sw a y i :=
  LibAccMod2Affine.sw_congr a x y

theorem fib_step (L : Nat) (al E : Nat → Bool) (a : Nat → Nat) (k W : Nat) :
    fibN (fun j => al (dv L j) && E j) (fun j => cntA al (dv L j)) a (L * W + L) k
      = fibN (fun j => al (dv L j) && E j) (fun j => cntA al (dv L j)) a (L * W) k
        + cond (al W && Nat.beq (cntA al W) k) (winS L E a W) 0 := by
  rw [fib_shift, sw_congr2 _ _ (fun t => (al W && Nat.beq (cntA al W) k) && E (L * W + t)) L (fun t ht => by
    show ((al (dv L (L * W + t)) && E (L * W + t)) && Nat.beq (cntA al (dv L (L * W + t))) k)
      = ((al W && Nat.beq (cntA al W) k) && E (L * W + t))
    rw [dvL L W t ht]
    cases al W <;> cases E (L * W + t) <;> cases Nat.beq (cntA al W) k <;> rfl), sw_gate L _ _ _ L]
  rfl

/-- **Block counts are sums of window sums over alive windows of rank k.** -/
theorem fib_win (L : Nat) (al E : Nat → Bool) (a : Nat → Nat) (k : Nat) : ∀ W,
    fibN (fun j => al (dv L j) && E j) (fun j => cntA al (dv L j)) a (L * W) k = hitS al (winS L E a) k W
  | 0 => rfl
  | W + 1 => by
    rw [show L * (W + 1) = L * W + L by lib_nat, fib_step, fib_win L al E a k W]
    rfl

theorem beta_lt (L : Nat) (hL : 0 < L) (al E : Nat → Bool) (W : Nat) :
    ∀ j, j < L * W → (al (dv L j) && E j) = true → cntA al (dv L j) < cntA al W := by
  intro j hj hd
  have ha : al (dv L j) = true := by
    cases h : al (dv L j)
    · rw [h] at hd; exact Bool.noConfusion hd
    · rfl
  have hw : dv L j < W := by
    have e := spec L j
    have hr := md_lt hL j
    match Nat.lt_or_ge (dv L j) W with
    | .inl h => exact h
    | .inr h =>
      have : L * W ≤ j := by
        rw [e]; exact Nat.le_trans (Nat.mul_le_mul_left L h) (Nat.le_add_right _ _)
      exact absurd hj (Nat.not_lt_of_ge this)
  exact mono al (dv L j) W hw ha
where
  mono (al : Nat → Bool) (w : Nat) : ∀ W, w < W → al w = true → cntA al w < cntA al W
    | 0, h, _ => absurd h (Nat.not_lt_zero w)
    | W + 1, h, ha => by
      rw [cntA_succ]
      match Nat.lt_or_ge w W with
      | .inl hl => exact Nat.lt_of_lt_of_le (mono al w W hl ha) (Nat.le_add_right _ _)
      | .inr hg =>
        have e : w = W := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [← e, ha]; exact Nat.lt_succ_self _

theorem fib_md3 (L : Nat) (al E : Nat → Bool) (a : Nat → Nat) (W : Nat)
    (hg : ∀ w, al w = true → md 3 (winS L E a w) = 0) (k : Nat) :
    md 3 (fibN (fun j => al (dv L j) && E j) (fun j => cntA al (dv L j)) a (L * W) k) = 0 := by
  rw [fib_win]; exact hit_md3 al _ k hg W

theorem fib_md5 (L : Nat) (al E : Nat → Bool) (a : Nat → Nat) (W c : Nat) (hc : c < 5)
    (hg : ∀ w, al w = true → md 5 (winS L E a w) = c) (k : Nat) (hk : k < cntA al W) :
    md 5 (fibN (fun j => al (dv L j) && E j) (fun j => cntA al (dv L j)) a (L * W) k) = c := by
  rw [fib_win]; exact hit_md5 al _ c k hc hg W hk

end LibAccCompress

#print axioms LibAccCompress.cntA_succ
#print axioms LibAccCompress.hit_ge
#print axioms LibAccCompress.hit_md3
#print axioms LibAccCompress.hit_md5
#print axioms LibAccCompress.dvL
#print axioms LibAccCompress.fib_shift
#print axioms LibAccCompress.sw_gate
#print axioms LibAccCompress.sw_congr2
#print axioms LibAccCompress.fib_step
#print axioms LibAccCompress.fib_win
#print axioms LibAccCompress.beta_lt
#print axioms LibAccCompress.fib_md3
#print axioms LibAccCompress.fib_md5
