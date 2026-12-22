import lib.acc.AccBottomFan
/-
  lib/acc/AccKillT.lean — T46 shared library, P vs NP cell 5' (round 341, walls W53/W58: killing MOD_6 linear forms).
  Super-block restriction. For s linear forms a_i (the input forms gA Gs i of a gate list, s < 2 · 3^k) cut the input
  into windows of length L = 2s + 3^k with the F_3 Chevalley–Warning blocks of AccGenMain (block sums ≡ 0 mod 3, size
  ≢ 0 mod 5), group the windows s + 1 at a time, and in each group g choose a nonzero 0/1 vector yG g over its s + 1
  windows with all s parity forms Σ_r y_r (block sum of a_i in window r) ≡ 0 (mod 2) (cwB_fn, a function version of
  AccCWF2.cwB_gen). Super-block g = union of the chosen blocks of group g (DK, βK). Then on n' = L (s+1) G bits:
  every super-block index is < G (kill_hb), every super-block sum of every form is ≡ 0 (mod 6) (kill_fib), every
  super-block is nonempty (kill_ne), and for every u the embedded input has all s forms ≡ 0 (mod 6) (kill_emb).
  So t arbitrary MOD_6 linear forms are killed on a subcube of dimension G = n' / ((2t + 3^k)(t + 1)).
    hitI, fib_stepI, fib_winI, hit_shift, hit_none, dv_lt, dv_ne_hi, hit_grp, Lk, cG, fF, yG, sumE_one, cwB_fn, alK,
    DK, βK, al_at, grp_sw, sw_ne, md6_sw, kill_fib, kill_ne, kill_hb, kill_emb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccKillT
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccFormTab (md6_of)
open LibAccBlocks (embB fibN swB md3_sw)
open LibAccCompress (winS fib_shift sw_gate sw_congr2 dvL)
open LibAccCW1 (evL)
open LibAccCW2 (linL linV evL_lin lenLe lenLe_lin)
open LibAccCWF2 (sumE Bin srchNZB nzB_some nzB_none allH_spec allH_ext allH_zero cwB_sum sumB_md sumB_congr polyH_md
  indH polyHV)
open LibAccMixedCW (oX)
open LibAccMixedMain (posL_lin pw3_pos)
open LibAccGenWin (gA)
open LibAccGenMain (Ew win3 h0_main)
open LibAccBottomFan (lin_bin)
open LibAccLucasT (pw3)

abbrev BG := Prod Nat (Prod (Nat → Nat) (Nat → Nat))

/-- Σ_{w < W, al w, ι w = k} g w. -/
def hitI (al : Nat → Bool) (ι : Nat → Nat) (g : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 => hitI al ι g k W + cond (al W && Nat.beq (ι W) k) (g W) 0

theorem fib_stepI (L : Nat) (al E : Nat → Bool) (ι : Nat → Nat) (a : Nat → Nat) (k W : Nat) :
    fibN (fun j => al (dv L j) && E j) (fun j => ι (dv L j)) a (L * W + L) k
      = fibN (fun j => al (dv L j) && E j) (fun j => ι (dv L j)) a (L * W) k
        + cond (al W && Nat.beq (ι W) k) (winS L E a W) 0 := by
  rw [fib_shift, sw_congr2 _ _ (fun t => (al W && Nat.beq (ι W) k) && E (L * W + t)) L (fun t ht => by
    show ((al (dv L (L * W + t)) && E (L * W + t)) && Nat.beq (ι (dv L (L * W + t))) k)
      = ((al W && Nat.beq (ι W) k) && E (L * W + t))
    rw [dvL L W t ht]
    cases al W <;> cases E (L * W + t) <;> cases Nat.beq (ι W) k <;> rfl), sw_gate L _ _ _ L]
  rfl

theorem fib_winI (L : Nat) (al E : Nat → Bool) (ι : Nat → Nat) (a : Nat → Nat) (k : Nat) : ∀ W,
    fibN (fun j => al (dv L j) && E j) (fun j => ι (dv L j)) a (L * W) k = hitI al ι (winS L E a) k W
  | 0 => rfl
  | W + 1 => by
    rw [show L * (W + 1) = L * W + L by lib_nat, fib_stepI, fib_winI L al E ι a k W]
    rfl

theorem hit_shift (al : Nat → Bool) (ι : Nat → Nat) (g : Nat → Nat) (k N : Nat) : ∀ i,
    hitI al ι g k (N + i) = hitI al ι g k N + sw (fun t => g (N + t)) (fun t => al (N + t) && Nat.beq (ι (N + t)) k) i
  | 0 => (Nat.add_zero _).symm
  | i + 1 => by
    show hitI al ι g k (N + i) + cond (al (N + i) && Nat.beq (ι (N + i)) k) (g (N + i)) 0
      = hitI al ι g k N + (sw (fun t => g (N + t)) (fun t => al (N + t) && Nat.beq (ι (N + t)) k) i
        + cond (al (N + i) && Nat.beq (ι (N + i)) k) (g (N + i)) 0)
    rw [hit_shift al ι g k N i, Nat.add_assoc]

theorem cond_ne (b : Bool) (u v : Nat) (h : u ≠ v) (x : Nat) : cond (b && Nat.beq u v) x 0 = 0 := by
  rw [beq_ne h]; cases b <;> rfl

theorem hit_none (al : Nat → Bool) (ι : Nat → Nat) (g : Nat → Nat) (k : Nat) : ∀ W, (∀ w, w < W → ι w ≠ k) →
    hitI al ι g k W = 0
  | 0, _ => rfl
  | W + 1, h => by
    show hitI al ι g k W + cond (al W && Nat.beq (ι W) k) (g W) 0 = 0
    rw [hit_none al ι g k W (fun w hw => h w (Nat.lt_succ_of_lt hw)), cond_ne _ _ _ (h W (Nat.lt_succ_self W))]

theorem dv_lt (M : Nat) (_hM : 0 < M) (X Y : Nat) (h : X < M * Y) : dv M X < Y := by
  have e := spec M X
  match Nat.lt_or_ge (dv M X) Y with
  | .inl q => exact q
  | .inr q =>
    have : M * Y ≤ X := by
      rw [e]; exact Nat.le_trans (Nat.mul_le_mul_left M q) (Nat.le_add_right _ _)
    exact absurd h (Nat.not_lt_of_ge this)

theorem dv_ne_hi (M : Nat) (hM : 0 < M) (k t : Nat) : dv M (M * k + M + t) ≠ k := by
  intro e
  have s := spec M (M * k + M + t)
  rw [e] at s
  have hl := md_lt hM (M * k + M + t)
  have : M * k + M + t < M * k + M := by
    conv => lhs; rw [s]
    exact Nat.add_lt_add_left hl _
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ t) this) (Nat.lt_irrefl _)

theorem sw_allF (a : Nat → Nat) (x : Nat → Bool) : ∀ i, (∀ t, t < i → x t = false) → sw a x i = 0
  | 0, _ => rfl
  | i + 1, h => by
    show sw a x i + cond (x i) (a i) 0 = 0
    rw [sw_allF a x i (fun t ht => h t (Nat.lt_succ_of_lt ht)), h i (Nat.lt_succ_self i)]
    rfl

/-- **Group sums: the windows of group k are M k, …, M k + M − 1.** -/
theorem hit_grp (al : Nat → Bool) (g : Nat → Nat) (M : Nat) (hM : 0 < M) (G k : Nat) (hk : k < G) :
    hitI al (fun w => dv M w) g k (M * G) = sw (fun r => g (M * k + r)) (fun r => al (M * k + r)) M := by
  match Nat.le.dest hk with
  | ⟨e, he⟩ =>
    rw [← he, show M * (k + 1 + e) = M * k + M + M * e by lib_nat, hit_shift, hit_shift]
    rw [hit_none al _ g k (M * k) (fun w hw => Nat.ne_of_lt (dv_lt M hM w k hw))]
    rw [sw_allF _ _ (M * e) (fun t _ => by
      show (al (M * k + M + t) && Nat.beq (dv M (M * k + M + t)) k) = false
      rw [beq_ne (dv_ne_hi M hM k t)]; cases al (M * k + M + t) <;> rfl)]
    rw [sw_congr2 _ _ (fun r => al (M * k + r)) M (fun r hr => by
      show (al (M * k + r) && Nat.beq (dv M (M * k + r)) k) = al (M * k + r)
      rw [dvL M k r hr, LibMod.beq_self]; cases al (M * k + r) <;> rfl)]
    rw [Nat.zero_add, Nat.add_zero]

def Lk (Gs : List BG) (k : Nat) : Nat := 2 * Gs.length + pw3 k

def cG (Gs : List BG) (k g i r : Nat) : Nat := winS (Lk Gs k) (Ew Gs k) (gA Gs i) ((Gs.length + 1) * g + r)

def fF (Gs : List BG) (k g i : Nat) : List (Prod Nat (List Nat)) := linL (cG Gs k g i) (Gs.length + 1)

def yG (Gs : List BG) (k g : Nat) : Nat → Nat := oX (srchNZB (Gs.length + 1) (indH (fF Gs k g) Gs.length))

theorem sumE_one : ∀ r, sumE (fun _ => 1) r = r
  | 0 => rfl
  | r + 1 => by show sumE (fun _ => 1) r + 1 = r + 1; rw [sumE_one r]

/-- **Level 2 as a function: a nonzero 0/1 solution of the s parity forms of group g.** -/
theorem cwB_fn (Gs : List BG) (k g : Nat) :
    Bin (yG Gs k g) ∧ (∃ r, r < Gs.length + 1 ∧ yG Gs k g r ≠ 0) ∧
      ∀ i, i < Gs.length → md 2 (evL (fF Gs k g i) (yG Gs k g)) = 0 := by
  have key : ∀ o, srchNZB (Gs.length + 1) (indH (fF Gs k g) Gs.length) = o →
      Bin (oX o) ∧ (∃ r, r < Gs.length + 1 ∧ oX o r ≠ 0) ∧
        ∀ i, i < Gs.length → md 2 (evL (fF Gs k g i) (oX o)) = 0 := by
    intro o ho
    cases o with
    | some x =>
      match nzB_some _ _ x ho with
      | ⟨r1, r2, r3⟩ =>
        refine ⟨r2, r3, allH_spec (fF Gs k g) x Gs.length ?_⟩
        cases ha : LibAccCWF2.allH (fF Gs k g) x Gs.length
        · exact absurd (show indH (fF Gs k g) Gs.length x = 0 by
            show cond (LibAccCWF2.allH (fF Gs k g) x Gs.length) 1 0 = 0; rw [ha]; rfl) r1
        · rfl
    | none =>
      exfalso
      have e := nzB_none _ (indH (fF Gs k g) Gs.length) (fun x y e => by
        show cond _ 1 0 = cond _ 1 0; rw [allH_ext (fF Gs k g) x y e Gs.length]) ho
      have hlt : sumE (fun _ => 1) Gs.length < Gs.length + 1 := by rw [sumE_one]; exact Nat.lt_succ_self _
      have c := cwB_sum (fF Gs k g) (fun _ => 1) (fun i => lenLe_lin (cG Gs k g i) (Gs.length + 1)) _ Gs.length hlt
      rw [sumB_md, sumB_congr _ (fun x => md 2 (polyHV (fF Gs k g) x Gs.length)) (indH (fF Gs k g) Gs.length)
        (fun x => polyH_md (fF Gs k g) x Gs.length), e] at c
      have z : indH (fF Gs k g) Gs.length (fun _ => 0) = 1 := by
        show cond (LibAccCWF2.allH (fF Gs k g) (fun _ => 0) Gs.length) 1 0 = 1
        rw [allH_zero (fF Gs k g) (fun i => posL_lin (cG Gs k g i) (Gs.length + 1))]
        rfl
      rw [z] at c
      exact absurd c (by decide)
  exact key _ rfl

def alK (Gs : List BG) (k w : Nat) : Bool := !Nat.beq (yG Gs k (dv (Gs.length + 1) w) (md (Gs.length + 1) w)) 0

def DK (Gs : List BG) (k j : Nat) : Bool := alK Gs k (dv (Lk Gs k) j) && Ew Gs k j

def βK (Gs : List BG) (k j : Nat) : Nat := dv (Gs.length + 1) (dv (Lk Gs k) j)

theorem al_at (Gs : List BG) (k g r : Nat) (hr : r < Gs.length + 1) :
    alK Gs k ((Gs.length + 1) * g + r) = !Nat.beq (yG Gs k g r) 0 := by
  have q := md_unique hr (rfl : (Gs.length + 1) * g + r = (Gs.length + 1) * g + r)
  show (!Nat.beq (yG Gs k (dv (Gs.length + 1) ((Gs.length + 1) * g + r)) (md (Gs.length + 1) ((Gs.length + 1) * g + r))) 0)
    = _
  rw [q.1, q.2]

/-- **The super-block sum of a form is the group's level-2 sum.** -/
theorem grp_sw (Gs : List BG) (k G g : Nat) (hg : g < G) (a : Nat → Nat) :
    fibN (DK Gs k) (βK Gs k) a (Lk Gs k * ((Gs.length + 1) * G)) g
      = sw (fun r => winS (Lk Gs k) (Ew Gs k) a ((Gs.length + 1) * g + r)) (fun r => !Nat.beq (yG Gs k g r) 0)
          (Gs.length + 1) := by
  show fibN (fun j => alK Gs k (dv (Lk Gs k) j) && Ew Gs k j) (fun j => (fun w => dv (Gs.length + 1) w) (dv (Lk Gs k) j))
    a (Lk Gs k * ((Gs.length + 1) * G)) g = _
  rw [fib_winI, hit_grp _ _ _ (Nat.succ_pos _) G g hg]
  exact sw_congr2 _ _ _ _ (fun r hr => al_at Gs k g r hr)

theorem sw_ne (f : Nat → Nat) (y : Nat → Bool) (r : Nat) (hy : y r = true) (hf : f r ≠ 0) :
    ∀ N, r < N → sw f y N ≠ 0
  | 0, h => absurd h (Nat.not_lt_zero r)
  | N + 1, h => by
    show sw f y N + cond (y N) (f N) 0 ≠ 0
    match Nat.lt_or_ge r N with
    | .inl q =>
      intro e
      exact sw_ne f y r hy hf N q (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)))
    | .inr q =>
      have e : r = N := Nat.le_antisymm (Nat.le_of_lt_succ h) q
      rw [← e, hy]
      intro z
      exact hf (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq z)))

theorem md6_sw (c : Nat → Nat) (y : Nat → Bool) : ∀ m, (∀ k, k < m → md 6 (c k) = 0) → md 6 (sw c y m) = 0
  | 0, _ => rfl
  | m + 1, h => by
    show md 6 (sw c y m + cond (y m) (c m) 0) = 0
    rw [md_add (by decide : 0 < 6), md6_sw c y m (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    cases y m
    · rfl
    · show md 6 (0 + md 6 (c m)) = 0
      rw [h m (Nat.lt_succ_self m)]; rfl

/-- **Every super-block sum of every form is ≡ 0 (mod 6).** -/
theorem kill_fib (Gs : List BG) (k G g i : Nat) (hg : g < G) (hi : i < Gs.length) :
    md 6 (fibN (DK Gs k) (βK Gs k) (gA Gs i) (Lk Gs k * ((Gs.length + 1) * G)) g) = 0 := by
  rw [grp_sw Gs k G g hg]
  apply md6_of
  · show md 2 (sw (cG Gs k g i) (fun r => !Nat.beq (yG Gs k g r) 0) (Gs.length + 1)) = 0
    rw [← lin_bin _ _ (cwB_fn Gs k g).1, ← evL_lin]
    exact (cwB_fn Gs k g).2.2 i hi
  · exact md3_sw _ _ _ (fun r _ => win3 Gs k ((Gs.length + 1) * g + r) i hi)

/-- **Every super-block is nonempty.** -/
theorem kill_ne (Gs : List BG) (k G g : Nat) (hs : Gs.length < 2 * pw3 k) (hg : g < G) :
    fibN (DK Gs k) (βK Gs k) (fun _ => 1) (Lk Gs k * ((Gs.length + 1) * G)) g ≠ 0 := by
  rw [grp_sw Gs k G g hg]
  match (cwB_fn Gs k g).2.1 with
  | ⟨r, hr, hy⟩ =>
    refine sw_ne _ _ r ?_ ?_ _ hr
    · show (!Nat.beq (yG Gs k g r) 0) = true
      cases q : Nat.beq (yG Gs k g r) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true q) hy
    · intro z
      apply h0_main Gs k hs ((Gs.length + 1) * g + r)
      show md 5 (winS (Lk Gs k) (Ew Gs k) (fun _ => 1) ((Gs.length + 1) * g + r)) = 0
      rw [z]; rfl

theorem kill_hb (Gs : List BG) (k G : Nat) : ∀ j, j < Lk Gs k * ((Gs.length + 1) * G) → DK Gs k j = true → βK Gs k j < G :=
  fun _ hj _ => dv_lt _ (Nat.succ_pos _) _ _ (dv_lt _ (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _)) _ _ hj)

/-- **Killing restriction: for every u, every form vanishes mod 6 on the embedded input.** -/
theorem kill_emb (Gs : List BG) (k G : Nat) (u : Nat → Bool) (i : Nat) (hi : i < Gs.length) :
    md 6 (sw (gA Gs i) (embB (DK Gs k) (βK Gs k) u) (Lk Gs k * ((Gs.length + 1) * G))) = 0 := by
  rw [swB (DK Gs k) (βK Gs k) (gA Gs i) u G _ (kill_hb Gs k G)]
  exact md6_sw _ u G (fun g hg => kill_fib Gs k G g i hg hi)

end LibAccKillT

#print axioms LibAccKillT.fib_stepI
#print axioms LibAccKillT.fib_winI
#print axioms LibAccKillT.hit_shift
#print axioms LibAccKillT.cond_ne
#print axioms LibAccKillT.hit_none
#print axioms LibAccKillT.dv_lt
#print axioms LibAccKillT.dv_ne_hi
#print axioms LibAccKillT.sw_allF
#print axioms LibAccKillT.hit_grp
#print axioms LibAccKillT.sumE_one
#print axioms LibAccKillT.cwB_fn
#print axioms LibAccKillT.al_at
#print axioms LibAccKillT.grp_sw
#print axioms LibAccKillT.sw_ne
#print axioms LibAccKillT.md6_sw
#print axioms LibAccKillT.kill_fib
#print axioms LibAccKillT.kill_ne
#print axioms LibAccKillT.kill_hb
#print axioms LibAccKillT.kill_emb
