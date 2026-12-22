import lib.acc.AccLayer
import lib.acc.AccTopGen
/-
  lib/acc/AccLayGen.lean — T46 shared library, P vs NP cell 5' (round 335, wall W57: MOD_6 circuits of any depth,
  target MOD_5). General layered MOD_6 circuits: s0 bottom gates g = (w, (a, f)) with value w · f(Σ a_j x_j mod 6)
  (AccGenBlocks.gvG), then layers of gates [F((c + Σ_i w_i b_i) mod 6)] (AccLayer), output gate 0 of the last layer
  (ComputesLG; gate functions arbitrary everywhere, gates read the whole previous layer, so these are circuits).
  The F_3 window blocks turn every bottom value into K_i + W_i · parity_i mod 6 (gate_G), which the first layer absorbs
  into its constants and weights (trL, gval_tr); the result is a layered circuit over parities (restrictL), so
  AccLayer.lay_lb applies (blocks_lbL); truncation and windows as in AccD3Gen give lay_exp: with s0 < 2 · 3^k and
  n ≥ (2 s0 + 3^k) · 4 (2b + 8), 2^(b+1) ≤ 2 + bnd s0 2 (layers), the layer-by-layer size bound of AccLayer.
    gI, ComputesLG, lsum_congr, gval_congr, layV_congr, lsum6, lsum_split, okI, trL, gval_tr, restrictL, blocks_lbL,
    computes_restrictL, mixed_EGL, mixed_winL, lay_main, lay_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLayGen
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN swB md5_sw md5_c)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc pfx alvE cls_pig)
open LibAccGenBlocks (gvG okG3 trG gate_G add6)
open LibAccGenWin (gA okG3_of)
open LibAccGenMain (Ew win3 h0_main)
open LibAccTopGen (chT chT_exp)
open LibAccLayer (LG lsum gval layV b0 ComputesL bnd lay_lb)
open LibAccLucasT (pw3)
open LibAccMixedMain (pw3_pos)
open LibAccMixedExp (pw2)

abbrev BG := Prod Nat (Prod (Nat → Nat) (Nat → Nat))

def gI : List BG → Nat → BG
  | [] => fun _ => (0, (fun _ => 0, fun _ => 0))
  | g :: Gs => fun i => match i with
    | 0 => g
    | i + 1 => gI Gs i

theorem gA_gI : ∀ (Gs : List BG) (i : Nat), gA Gs i = (gI Gs i).2.1
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Gs, i + 1 => gA_gI Gs i

/-- general layered circuit: bottom gates Gs, first layer (m1, G1), further layers Ls. -/
def ComputesLG (n : Nat) (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) : Prop :=
  ∀ x : Nat → Bool, layV Gs.length (fun i => gvG n x (gI Gs i)) ((m1, G1) :: Ls) 0
    = cond (Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) 1 0

theorem lsum_congr (w b b' : Nat → Nat) (h : ∀ i, b i = b' i) : ∀ k, lsum w b k = lsum w b' k
  | 0 => rfl
  | k + 1 => by
    show lsum w b k + w k * b k = lsum w b' k + w k * b' k
    rw [lsum_congr w b b' h k, h k]

theorem gval_congr (m : Nat) (b b' : Nat → Nat) (h : ∀ i, b i = b' i) (g : LG) : gval m b g = gval m b' g := by
  show cond (g.2.2 (md 6 (g.1 + lsum g.2.1 b m))) 1 0 = cond (g.2.2 (md 6 (g.1 + lsum g.2.1 b' m))) 1 0
  rw [lsum_congr g.2.1 b b' h m]

theorem layV_congr : ∀ (Ls : List (Prod Nat (Nat → LG))) (m : Nat) (b b' : Nat → Nat), (∀ i, b i = b' i) →
    ∀ i, layV m b Ls i = layV m b' Ls i
  | [], _, _, _, h => h
  | (m', G) :: Ls, m, b, b', h =>
    layV_congr Ls m' (fun j => gval m b (G j)) (fun j => gval m b' (G j)) (fun j => gval_congr m b b' h (G j))

theorem lsum6 (w b b' : Nat → Nat) : ∀ k, (∀ i, i < k → md 6 (b i) = md 6 (b' i)) → md 6 (lsum w b k) = md 6 (lsum w b' k)
  | 0, _ => rfl
  | k + 1, h => by
    show md 6 (lsum w b k + w k * b k) = md 6 (lsum w b' k + w k * b' k)
    apply add6 _ _ _ _ (lsum6 w b b' k (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    rw [md_mul (by decide : 0 < 6), h k (Nat.lt_succ_self k), ← md_mul (by decide : 0 < 6)]

theorem lsum_split (w K W p : Nat → Nat) (c : Nat) : ∀ k,
    c + lsum w (fun i => K i + W i * p i) k = (c + lsum w K k) + lsum (fun i => w i * W i) p k
  | 0 => rfl
  | k + 1 => by
    show c + (lsum w (fun i => K i + W i * p i) k + w k * (K k + W k * p k))
      = (c + (lsum w K k + w k * K k)) + (lsum (fun i => w i * W i) p k + w k * W k * p k)
    have e := lsum_split w K W p c k
    generalize lsum w (fun i => K i + W i * p i) k = A at e
    generalize lsum w K k = B at e
    generalize lsum (fun i => w i * W i) p k = C at e
    generalize w k = a
    generalize K k = b
    generalize W k = d
    generalize p k = q
    rw [show c + (A + a * (b + d * q)) = (c + A) + a * b + a * d * q by lib_nat, e]
    lib_nat

theorem okI (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) : ∀ (Gs : List BG), okG3 D bm n m Gs →
    ∀ i, i < Gs.length → ∀ k, k < m → md 3 (fibN D bm (gI Gs i).2.1 n k) = 0
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, ⟨h1, _⟩, 0, _ => h1
  | _ :: Gs, ⟨_, h2⟩, i + 1, hi => okI D bm n m Gs h2 i (Nat.lt_of_succ_lt_succ hi)

def Kc (Gs : List BG) (i : Nat) : Nat := (gI Gs i).1 * (gI Gs i).2.2 0

def Wc (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) (Gs : List BG) (i : Nat) : Nat := (trG D bm n (gI Gs i)).1

def Sc (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) (Gs : List BG) (i : Nat) : Nat → Bool := (trG D bm n (gI Gs i)).2

def trL (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) (Gs : List BG) (g : LG) : LG :=
  (g.1 + lsum g.2.1 (Kc Gs) Gs.length, (fun i => g.2.1 i * Wc D bm n Gs i, g.2.2))

theorem gval_tr (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) (hb : ∀ j, j < n → D j = true → bm j < mm)
    (Gs : List BG) (hok : okG3 D bm n mm Gs) (y : Nat → Bool) (g : LG) :
    gval Gs.length (fun i => gvG n (embB D bm y) (gI Gs i)) g = gval Gs.length (b0 mm y (Sc D bm n Gs)) (trL D bm n Gs g) := by
  have e1 : md 6 (lsum g.2.1 (fun i => gvG n (embB D bm y) (gI Gs i)) Gs.length)
      = md 6 (lsum g.2.1 (fun i => Kc Gs i + Wc D bm n Gs i * b0 mm y (Sc D bm n Gs) i) Gs.length) :=
    lsum6 _ _ _ Gs.length (fun i hi => gate_G D bm n mm hb y (gI Gs i) (okI D bm n mm Gs hok i hi))
  have e2 : md 6 (g.1 + lsum g.2.1 (fun i => gvG n (embB D bm y) (gI Gs i)) Gs.length)
      = md 6 (g.1 + lsum g.2.1 (Kc Gs) Gs.length + lsum (fun i => g.2.1 i * Wc D bm n Gs i) (b0 mm y (Sc D bm n Gs)) Gs.length) := by
    rw [← lsum_split]
    exact add6 _ _ _ _ rfl e1
  show cond (g.2.2 (md 6 (g.1 + lsum g.2.1 (fun i => gvG n (embB D bm y) (gI Gs i)) Gs.length))) 1 0
    = cond (g.2.2 (md 6 (g.1 + lsum g.2.1 (Kc Gs) Gs.length
      + lsum (fun i => g.2.1 i * Wc D bm n Gs i) (b0 mm y (Sc D bm n Gs)) Gs.length))) 1 0
  rw [e2]

/-- **Block restriction of general layered circuits: a layered circuit over parities.** -/
theorem restrictL (D : Nat → Bool) (bm : Nat → Nat) (n mm c : Nat) (Gs : List BG) (m1 : Nat) (G1 : Nat → LG)
    (Ls : List (Prod Nat (Nat → LG))) (hb : ∀ j, j < n → D j = true → bm j < mm) (hok : okG3 D bm n mm Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < mm → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesLG n Gs m1 G1 Ls) :
    ComputesL mm (Sc D bm n Gs) Gs.length ((m1, fun j => trL D bm n Gs (G1 j)) :: Ls) := by
  intro y
  have r := hf (embB D bm y)
  show layV m1 (fun j => gval Gs.length (b0 mm y (Sc D bm n Gs)) (trL D bm n Gs (G1 j))) Ls 0 = _
  rw [← layV_congr Ls m1 _ _ (fun j => gval_tr D bm n mm hb Gs hok y (G1 j)) 0,
    ← md5_c c _ hc1 hc2, ← md5_sw _ c y mm sz, ← swB D bm (fun _ => 1) y mm n hb]
  exact r

theorem blocks_lbL (D : Nat → Bool) (bm : Nat → Nat) (n a b c : Nat) (Gs : List BG) (m1 : Nat) (G1 : Nat → LG)
    (Ls : List (Prod Nat (Nat → LG)))
    (hb : ∀ j, j < n → D j = true → bm j < a + 2 + b + 4) (hok : okG3 D bm n (a + 2 + b + 4) Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < a + 2 + b + 4 → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesLG n Gs m1 G1 Ls) : chT (a + 2 + b + 4) b (2 + bnd Gs.length 2 ((m1, G1) :: Ls)) :=
  lay_lb (a + 2) b (Sc D bm n Gs) Gs.length ((m1, fun j => trL D bm n Gs (G1 j)) :: Ls)
    (restrictL D bm n _ c Gs m1 G1 Ls hb hok hc1 hc2 sz hf)

theorem computes_restrictL (n n' : Nat) (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG)))
    (h : n' ≤ n) (hf : ComputesLG n Gs m1 G1 Ls) : ComputesLG n' Gs m1 G1 Ls := by
  intro x
  have r := hf (trc n' x)
  rw [sw_trunc (fun _ => 1) x n' n h] at r
  rw [← r]
  exact layV_congr _ Gs.length _ _ (fun i => by
    show (gI Gs i).1 * (gI Gs i).2.2 (md 6 (sw (gI Gs i).2.1 x n'))
      = (gI Gs i).1 * (gI Gs i).2.2 (md 6 (sw (gI Gs i).2.1 (trc n' x) n))
    rw [sw_trunc _ x n' n h]) 0

theorem mixed_EGL (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) (L W a b c : Nat)
    (E : Nat → Bool) (hL : 0 < L) (hc1 : 0 < c) (hc2 : c < 5)
    (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (hm : cntA (alvE L E c) W = a + 2 + b + 4) (hf : ComputesLG (L * W) Gs m1 G1 Ls) :
    chT (a + 2 + b + 4) b (2 + bnd Gs.length 2 ((m1, G1) :: Ls)) := by
  refine blocks_lbL (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) _ a b c Gs m1 G1 Ls
    ?_ ?_ hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · exact okG3_of _ _ _ _ Gs (fun i hi k _ => fib_md3 _ _ _ _ W (fun w _ => h3 w i hi) k)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

theorem mixed_winL (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) (L W a b : Nat)
    (E : Nat → Bool) (hL : 0 < L) (h3 : ∀ w i, i < Gs.length → md 3 (winS L E (gA Gs i) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesLG (L * W) Gs m1 G1 Ls) : chT (a + 2 + b + 4) b (2 + bnd Gs.length 2 ((m1, G1) :: Ls)) :=
  match cls_pig L E h0 W _ hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match pfx (alvE L E c) W _ hT with
    | ⟨W', hW', hc⟩ =>
      mixed_EGL Gs m1 G1 Ls L W' a b c E hL hc1 hc2 h3 hc
        (computes_restrictL (L * W) (L * W') Gs m1 G1 Ls (Nat.mul_le_mul_left L hW') hf)

theorem lay_main (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) (k W a b : Nat)
    (hs : Gs.length < 2 * pw3 k) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesLG ((2 * Gs.length + pw3 k) * W) Gs m1 G1 Ls) :
    chT (a + 2 + b + 4) b (2 + bnd Gs.length 2 ((m1, G1) :: Ls)) :=
  mixed_winL Gs m1 G1 Ls (2 * Gs.length + pw3 k) W a b (Ew Gs k)
    (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _))
    (fun w i hi => win3 Gs k w i hi) (fun w => h0_main Gs k hs w) hW hf

/-- **Any-depth bound (cell 5', wall W57, target MOD_5): a layered MOD_6 circuit with s0 < 2 · 3^k general bottom
  gates and arbitrary gate functions computing MOD_5 on n ≥ (2 s0 + 3^k) · 4 (2b + 8) bits satisfies
  2^(b+1) ≤ 2 + bnd s0 2 (layers).** -/
theorem lay_exp (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) (k n b : Nat)
    (hs : Gs.length < 2 * pw3 k) (hn : (2 * Gs.length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesLG n Gs m1 G1 Ls) : pw2 (b + 1) ≤ 2 + bnd Gs.length 2 ((m1, G1) :: Ls) :=
  chT_exp b _ (lay_main Gs m1 G1 Ls k (4 * (b + 2 + 2 + b + 4)) (b + 2) b hs (Nat.le_refl _)
    (computes_restrictL n _ Gs m1 G1 Ls hn hf))

end LibAccLayGen

#print axioms LibAccLayGen.gA_gI
#print axioms LibAccLayGen.lsum_congr
#print axioms LibAccLayGen.gval_congr
#print axioms LibAccLayGen.layV_congr
#print axioms LibAccLayGen.lsum6
#print axioms LibAccLayGen.lsum_split
#print axioms LibAccLayGen.okI
#print axioms LibAccLayGen.gval_tr
#print axioms LibAccLayGen.restrictL
#print axioms LibAccLayGen.blocks_lbL
#print axioms LibAccLayGen.computes_restrictL
#print axioms LibAccLayGen.mixed_EGL
#print axioms LibAccLayGen.mixed_winL
#print axioms LibAccLayGen.lay_main
#print axioms LibAccLayGen.lay_exp
