/-
  lib/acc/AccPairModM.lean — T46 shared library, P vs NP cell 5' (round 489, W62a for every modulus m). The block-pair
  argument of AccRowSig, AccPairTouch, AccPairFk, AccPairWire with 6 replaced by any m > 0: depth-2 MOD_m circuits C2m
  (bottom gates read sw (a g) x mod m, the top reads the sum of their outputs mod m through any T); blocks of m inputs;
  fkM m x k = XOR over block pairs of their inner products. If C2m computes fkM and every gate has fan-in at most F
  then k*k <= k + F*W (dep2_fkWM), W the total fan-in; with n = m k inputs, W >= (n^2/m^2 - n/m)/F.
    C2m, md0, sw_mdz, sw_aN_zero, sw_aP_zero, row_sigM, blkM, embM, awM, tchM, blk_specM, zero_of_tchM, emb_blkM,
    c2_awM, pair_touchM, bvM, rowM, fkM, bv_embM, term_valM, row_valM, fk_valM, fk_embM, dep2_fkM, dep2_fkFM, nzM,
    faninM, tch_le_faninM, dep2_fkWM
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairWire
namespace LibAccPairModM
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccRowSig (mixA aP aN sw_mixA cond_split)
open LibAccPairTouch (anyT anyT_true anyT_false ipB uv sw_on ip_ev ip_zero)
open LibAccPairCount (pair_count pair_countF)
open LibAccPairFk (ip_congr ip_zero_r step_val)
open LibAccPairWire (ind_any gsum_shift)
open LibAccSignQ (blt_lt blt_ge)

def C2m (m n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun g => h g (md m (sw (a g) x n))) r))

theorem md0 (m : Nat) (hm : 0 < m) : md m 0 = 0 := md_of_lt hm hm

theorem sw_mdz (m : Nat) (hm : 0 < m) (a : Nat → Nat) (x : Nat → Bool) : ∀ L, (∀ i, i < L → x i = true → md m (a i) = 0) →
    md m (sw a x L) = 0
  | 0, _ => md0 m hm
  | L + 1, h => by
    show md m (sw a x L + cond (x L) (a L) 0) = 0
    rw [md_add hm, sw_mdz m hm a x L (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    cases hx : x L
    · show md m (0 + md m 0) = 0; rw [md0 m hm]; exact md0 m hm
    · show md m (0 + md m (a L)) = 0; rw [h L (Nat.lt_succ_self L) hx]; exact md0 m hm

theorem sw_aN_zero (m : Nat) (hm : 0 < m) (P : Nat → Bool) (a : Nat → Nat) (z : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → P j = false → md m (a j) = 0) : md m (sw (aN P a) z n) = 0 :=
  sw_mdz m hm _ z n (fun j hj _ => by
    show md m (cond (P j) 0 (a j)) = 0
    cases hp : P j
    · exact h j hj hp
    · exact md0 m hm)

theorem sw_aP_zero (m : Nat) (hm : 0 < m) (P : Nat → Bool) (a : Nat → Nat) (y : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → P j = true → md m (a j) = 0) : md m (sw (aP P a) y n) = 0 :=
  sw_mdz m hm _ y n (fun j hj _ => by
    show md m (cond (P j) (a j) 0) = 0
    cases hp : P j
    · exact md0 m hm
    · exact h j hj hp)

/-- **Rows of a depth-2 MOD_6 circuit are determined by the signature.** -/
theorem row_sigM (m : Nat) (hm : 0 < m) (P : Nat → Bool) (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (hA : ∀ g, g < r → isA g = true → ∀ j, j < n → P j = false → md m (a g j) = 0)
    (hB : ∀ g, g < r → isB g = true → ∀ j, j < n → P j = true → md m (a g j) = 0)
    (y y' : Nat → Bool)
    (h1 : md m (gsum (fun g => cond (isA g) (h g (md m (sw (aP P (a g)) y n))) 0) r)
      = md m (gsum (fun g => cond (isA g) (h g (md m (sw (aP P (a g)) y' n))) 0) r))
    (h2 : ∀ g, g < r → isA g = false → isB g = false →
      md m (sw (aP P (a g)) y n) = md m (sw (aP P (a g)) y' n))
    (z : Nat → Bool) : C2m m n r a h T (mixA P y z) = C2m m n r a h T (mixA P y' z) := by
  have key : ∀ w : Nat → Bool, gsum (fun g => h g (md m (sw (a g) (mixA P w z) n))) r
      = gsum (fun g => cond (isA g) (h g (md m (sw (aP P (a g)) w n))) 0) r
        + gsum (fun g => cond (isA g) 0 (h g (md m (sw (a g) (mixA P w z) n)))) r := by
    intro w
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases hAg : isA g
    · rfl
    · show h g (md m (sw (a g) (mixA P w z) n)) = h g (md m (sw (aP P (a g)) w n))
      rw [sw_mixA, md_add hm, sw_aN_zero m hm P (a g) z n (hA g hg hAg), Nat.add_zero, md_md hm]
  have rest : gsum (fun g => cond (isA g) 0 (h g (md m (sw (a g) (mixA P y z) n)))) r
      = gsum (fun g => cond (isA g) 0 (h g (md m (sw (a g) (mixA P y' z) n)))) r := by
    apply gsum_congr
    intro g hg
    cases hAg : isA g
    · show h g (md m (sw (a g) (mixA P y z) n)) = h g (md m (sw (a g) (mixA P y' z) n))
      rw [sw_mixA, sw_mixA, md_add hm, md_add hm (sw (aP P (a g)) y' n)]
      cases hBg : isB g
      · rw [h2 g hg hAg hBg]
      · rw [sw_aP_zero m hm P (a g) y n (hB g hg hBg), sw_aP_zero m hm P (a g) y' n (hB g hg hBg)]
    · rfl
  show T (md m (gsum (fun g => h g (md m (sw (a g) (mixA P y z) n))) r))
    = T (md m (gsum (fun g => h g (md m (sw (a g) (mixA P y' z) n))) r))
  rw [key y, key y', rest, md_add hm, h1, ← md_add hm]

def blkM (m b j : Nat) : Bool := Nat.beq (dv m j) b
def embM (m b c : Nat) (y z : Nat → Bool) : Nat → Bool :=
  mixA (blkM m b) (fun j => y (md m j)) (fun j => blkM m c j && z (md m j))
def awM (m b c : Nat) (a : Nat → Nat) : Nat → Nat := fun j => cond (blkM m b j || blkM m c j) (a j) 0
def tchM (m : Nat) (a : Nat → Nat) (b : Nat) : Bool := anyT (fun t => !(Nat.beq (md m (a (m * b + t))) 0)) m

theorem blk_specM (m : Nat) (_hm : 0 < m) {b j : Nat} (h : blkM m b j = true) : j = m * b + md m j := by
  have e : dv m j = b := LibMod.beq_true h
  have s := LibMod.spec m j
  rw [e] at s; exact s

theorem zero_of_tchM (m : Nat) (hm : 0 < m) (a : Nat → Nat) (b j : Nat) (ht : tchM m a b = false) (hj : blkM m b j = true) : md m (a j) = 0 := by
  have z := anyT_false _ m ht (md m j) (md_lt hm j)
  have z2 : Nat.beq (md m (a (m * b + md m j))) 0 = true := by
    cases q : Nat.beq (md m (a (m * b + md m j))) 0
    · have w : (!Nat.beq (md m (a (m * b + md m j))) 0) = false := z
      rw [q] at w; exact absurd w (fun e => Bool.noConfusion e)
    · rfl
  rw [← blk_specM m hm hj] at z2
  exact LibMod.beq_true z2

theorem emb_blkM (m : Nat) (b c : Nat) (y z : Nat → Bool) (j : Nat) (h : embM m b c y z j = true) : (blkM m b j || blkM m c j) = true := by
  cases hb : blkM m b j
  · have w : cond (blkM m b j) (y (md m j)) (blkM m c j && z (md m j)) = true := h
    rw [hb] at w
    cases hc : blkM m c j
    · rw [hc] at w; exact absurd w (fun e => Bool.noConfusion e)
    · rfl
  · rfl

theorem c2_awM (m : Nat) (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat) (y z : Nat → Bool) :
    C2m m n r a h T (embM m b c y z) = C2m m n r (fun g => awM m b c (a g)) h T (embM m b c y z) := by
  show T (md m (gsum (fun g => h g (md m (sw (a g) (embM m b c y z) n))) r))
    = T (md m (gsum (fun g => h g (md m (sw (awM m b c (a g)) (embM m b c y z) n))) r))
  rw [gsum_congr _ (fun g => h g (md m (sw (awM m b c (a g)) (embM m b c y z) n))) r (fun g _ => by
    rw [sw_on (a g) (awM m b c (a g)) _ n (fun j _ hx => by
      show a g j = cond (blkM m b j || blkM m c j) (a g j) 0
      rw [emb_blkM m b c y z j hx]; rfl)])]

/-- **Every block pair needs a gate touching both blocks.** -/
theorem pair_touchM (m : Nat) (hm : 0 < m) (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, C2m m n r a h T (embM m b c y z) = ipB y z m) :
    ∃ g, g < r ∧ tchM m (a g) b = true ∧ tchM m (a g) c = true := by
  cases hk : anyT (fun g => tchM m (a g) b && tchM m (a g) c) r
  · exfalso
    have no2 := anyT_false _ r hk
    have hA : ∀ g, g < r → (!tchM m (a g) c) = true → ∀ j, j < n → blkM m b j = false → md m (awM m b c (a g) j) = 0 := by
      intro g _ hg j _ hj
      show md m (cond (blkM m b j || blkM m c j) (a g j) 0) = 0
      rw [hj]
      cases hcj : blkM m c j
      · rfl
      · have tc : tchM m (a g) c = false := by
          cases q : tchM m (a g) c
          · rfl
          · rw [q] at hg; exact absurd hg (fun e => Bool.noConfusion e)
        exact zero_of_tchM m hm (a g) c j tc hcj
    have hB : ∀ g, g < r → tchM m (a g) c = true → ∀ j, j < n → blkM m b j = true → md m (awM m b c (a g) j) = 0 := by
      intro g hgr hg j _ hj
      show md m (cond (blkM m b j || blkM m c j) (a g j) 0) = 0
      rw [hj]
      have tb : tchM m (a g) b = false := by
        have w := no2 g hgr
        rw [hg, Bool.and_true] at w; exact w
      exact zero_of_tchM m hm (a g) b j tb hj
    obtain ⟨i, j, hij, hj6, heq⟩ := LibAccPhpEq.php_eq m
      (fun i => md m (gsum (fun g => cond (!tchM m (a g) c)
        (h g (md m (sw (aP (blkM m b) (awM m b c (a g))) (fun t => uv i (md m t)) n))) 0) r))
      (fun i _ => md_lt hm _)
    have rows := row_sigM m hm (blkM m b) n r (fun g => awM m b c (a g)) h T (fun g => !tchM m (a g) c) (fun g => tchM m (a g) c)
      hA hB (fun t => uv i (md m t)) (fun t => uv j (md m t)) heq
      (fun g _ h1 h2 => by
        cases q : tchM m (a g) c
        · rw [q] at h1; exact absurd h1 (fun e => Bool.noConfusion e)
        · rw [q] at h2; exact absurd h2 (fun e => Bool.noConfusion e))
    match j, hij, hj6 with
    | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
    | j' + 1, hij', hj6' =>
      have r1 := rows (fun t => blkM m c t && Nat.beq (md m t) j')
      have e1 := (c2_awM m n r a h T b c (uv i) (fun s => Nat.beq s j')).symm.trans
        ((hc (uv i) (fun s => Nat.beq s j')).symm.symm)
      have e2 := (c2_awM m n r a h T b c (uv (j' + 1)) (fun s => Nat.beq s j')).symm.trans
        (hc (uv (j' + 1)) (fun s => Nat.beq s j'))
      have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') m = true := by
        show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') m = true
        rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_succ_le hj6'), LibMod.beq_self]; rfl
      have v1 : ipB (uv i) (fun s => Nat.beq s j') m = false := by
        match i, hij' with
        | 0, _ => exact ip_zero _ m
        | i' + 1, hi =>
          show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') m = false
          rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
      have chain : ipB (uv i) (fun s => Nat.beq s j') m = ipB (uv (j' + 1)) (fun s => Nat.beq s j') m :=
        e1.symm.trans (r1.trans e2)
      rw [v1, v2] at chain
      exact absurd chain (fun e => Bool.noConfusion e)
  · obtain ⟨g, hg, hb⟩ := anyT_true _ r hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases q : tchM m (a g) b
      · rw [q] at hb; exact absurd hb (fun e => Bool.noConfusion e)
      · rfl
    · cases q : tchM m (a g) c
      · rw [q, Bool.and_false] at hb; exact absurd hb (fun e => Bool.noConfusion e)
      · rfl


def bvM (m : Nat) (x : Nat → Bool) (b : Nat) : Nat → Bool := fun s => x (m * b + s)
def rowM (m : Nat) (x : Nat → Bool) (c : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => xor (rowM m x c b) (ipB (bvM m x b) (bvM m x c) m)
def fkM (m : Nat) (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | c + 1 => xor (fkM m x c) (rowM m x c c)

theorem bv_embM (m : Nat) (b0 c0 : Nat) (y z : Nat → Bool) (d s : Nat) (hs : s < m) :
    bvM m (embM m b0 c0 y z) d s = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s) := by
  have u := md_unique (n := m) (a := m * d + s) hs rfl
  show cond (Nat.beq (dv m (m * d + s)) b0) (y (md m (m * d + s))) (Nat.beq (dv m (m * d + s)) c0 && z (md m (m * d + s)))
    = cond (Nat.beq d b0) (y s) (Nat.beq d c0 && z s)
  rw [u.1, u.2]

theorem term_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (b c : Nat) (hb : b < c) :
    ipB (bvM m (embM m b0 c0 y z) b) (bvM m (embM m b0 c0 y z) c) m = (Nat.beq b b0 && Nat.beq c c0 && ipB y z m) := by
  have E := bv_embM m b0 c0 y z
  cases q1 : Nat.beq b b0
  · cases q2 : Nat.beq b c0
    · have zb : ∀ s, s < m → bvM m (embM m b0 c0 y z) b s = (fun _ => false) s := fun s hs => by
        rw [E b s hs, q1, q2]; rfl
      rw [ip_congr _ (fun _ => false) _ (bvM m (embM m b0 c0 y z) c) m zb (fun _ _ => rfl), ip_zero]; rfl
    · have e : b = c0 := LibMod.beq_true q2
      have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (Nat.lt_trans hbc (e ▸ hb)))
      have n2 : Nat.beq c c0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
      have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, n2]; rfl
      rw [ip_congr _ (bvM m (embM m b0 c0 y z) b) _ (fun _ => false) m (fun _ _ => rfl) zc, ip_zero_r]; rfl
  · have e : b = b0 := LibMod.beq_true q1
    have n1 : Nat.beq c b0 = false := beq_ne (Nat.ne_of_gt (e ▸ hb))
    have yb : ∀ s, s < m → bvM m (embM m b0 c0 y z) b s = y s := fun s hs => by rw [E b s hs, q1]; rfl
    cases q2 : Nat.beq c c0
    · have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = (fun _ => false) s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ (bvM m (embM m b0 c0 y z) b) _ (fun _ => false) m (fun _ _ => rfl) zc, ip_zero_r]; rfl
    · have zc : ∀ s, s < m → bvM m (embM m b0 c0 y z) c s = z s := fun s hs => by
        rw [E c s hs, n1, q2]; rfl
      rw [ip_congr _ y _ z m yb zc]; rfl

theorem row_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) (c : Nat) :
    ∀ b, b ≤ c → rowM m (embM m b0 c0 y z) c b = (Nat.beq c c0 && Nat.blt b0 b && ipB y z m)
  | 0, _ => by
    show false = (Nat.beq c c0 && Nat.blt b0 0 && ipB y z m)
    rw [show Nat.blt b0 0 = false from blt_ge 0 b0 ▸ (by rw [Nat.zero_add])]
    cases Nat.beq c c0 <;> rfl
  | b + 1, h => by
    show xor (rowM m (embM m b0 c0 y z) c b) (ipB (bvM m (embM m b0 c0 y z) b) (bvM m (embM m b0 c0 y z) c) m) = _
    rw [row_valM m b0 c0 hbc y z c b (Nat.le_of_succ_le h), term_valM m b0 c0 hbc y z b c (Nat.lt_of_succ_le h)]
    have w := step_val b b0 (Nat.beq c c0) (ipB y z m)
    rw [← w]

theorem fk_valM (m : Nat) (b0 c0 : Nat) (hbc : b0 < c0) (y z : Nat → Bool) :
    ∀ c, fkM m (embM m b0 c0 y z) c = (Nat.blt c0 c && ipB y z m)
  | 0 => by
    show false = (Nat.blt c0 0 && ipB y z m)
    rw [show Nat.blt c0 0 = false from blt_ge 0 c0 ▸ (by rw [Nat.zero_add])]; rfl
  | c + 1 => by
    show xor (fkM m (embM m b0 c0 y z) c) (rowM m (embM m b0 c0 y z) c c) = _
    rw [fk_valM m b0 c0 hbc y z c, row_valM m b0 c0 hbc y z c c (Nat.le_refl c)]
    have w := step_val c c0 true (ipB y z m)
    cases q : Nat.beq c c0
    · have w' : xor (Nat.blt c0 c && ipB y z m) false = (Nat.blt c0 (c + 1) && ipB y z m) := by
        rw [q] at w
        have a1 : (true && Nat.blt c0 c && ipB y z m) = (Nat.blt c0 c && ipB y z m) := by cases Nat.blt c0 c <;> rfl
        have a2 : (true && Nat.blt c0 (c + 1) && ipB y z m) = (Nat.blt c0 (c + 1) && ipB y z m) := by
          cases Nat.blt c0 (c + 1) <;> rfl
        rw [a1, a2] at w
        rw [← w]; rfl
      rw [← w']
      rfl
    · have e : c = c0 := LibMod.beq_true q
      have z0 : Nat.blt c0 c0 = false := blt_ge c0 0
      rw [e, blt_lt hbc, z0, blt_lt (Nat.lt_succ_self c0)]
      cases ipB y z m <;> rfl

theorem fk_embM (m : Nat) (k b0 c0 : Nat) (hbc : b0 < c0) (hc : c0 < k) (y z : Nat → Bool) :
    fkM m (embM m b0 c0 y z) k = ipB y z m := by
  rw [fk_valM m b0 c0 hbc y z k, blt_lt hc]
  cases ipB y z m <;> rfl

/-- **Depth-2 MOD_6 circuits for fk.** -/
theorem dep2_fkM (m : Nat) (hm : 0 < m) (n r k : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m n r a h T x = fkM m x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (tchM m (a g) b)) k * gsum (fun b => ind (tchM m (a g) b)) k) r := by
  apply pair_count k r (fun g b => tchM m (a g) b)
  intro b c hb hc hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touchM m hm n r a h T b c (fun y z => (hC _).trans (fk_embM m k b c l hc y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touchM m hm n r a h T c b (fun y z => (hC _).trans (fk_embM m k c b l hb y z))
    exact ⟨g0, hg, h2, h1⟩

theorem dep2_fkFM (m : Nat) (hm : 0 < m) (n r k F : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m n r a h T x = fkM m x k)
    (hF : ∀ g, g < r → gsum (fun b => ind (tchM m (a g) b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun b => ind (tchM m (a g) b)) k) r := by
  apply pair_countF k r F (fun g b => tchM m (a g) b) _ hF
  intro b c hb hc hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touchM m hm n r a h T b c (fun y z => (hC _).trans (fk_embM m k b c l hc y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touchM m hm n r a h T c b (fun y z => (hC _).trans (fk_embM m k c b l hb y z))
    exact ⟨g0, hg, h2, h1⟩


def nzM (m v : Nat) : Bool := !(Nat.beq (md m v) 0)
def faninM (m : Nat) (a : Nat → Nat) (N : Nat) : Nat := gsum (fun j => ind (nzM m (a j))) N

theorem tch_le_faninM (m : Nat) (a : Nat → Nat) : ∀ k, gsum (fun b => ind (tchM m a b)) k ≤ faninM m a (m * k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    show gsum (fun b => ind (tchM m a b)) k + ind (tchM m a k) ≤ gsum (fun j => ind (nzM m (a j))) (m * k + m)
    rw [gsum_shift]
    exact Nat.add_le_add (tch_le_faninM m a k) (ind_any _ m)

/-- **Depth-2 MOD_m circuits for fkM, in wires.** -/
theorem dep2_fkWM (m : Nat) (hm : 0 < m) (n r k F : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m n r a h T x = fkM m x k)
    (hF : ∀ g, g < r → faninM m (a g) (m * k) ≤ F) :
    k * k ≤ k + F * gsum (fun g => faninM m (a g) (m * k)) r := by
  have p := dep2_fkFM m hm n r k F a h T hC (fun g hg => Nat.le_trans (tch_le_faninM m (a g) k) (hF g hg))
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F
    (gsum_le _ _ r (fun g _ => tch_le_faninM m (a g) k))) k)

end LibAccPairModM

#print axioms LibAccPairModM.md0
#print axioms LibAccPairModM.sw_mdz
#print axioms LibAccPairModM.sw_aN_zero
#print axioms LibAccPairModM.sw_aP_zero
#print axioms LibAccPairModM.row_sigM
#print axioms LibAccPairModM.blk_specM
#print axioms LibAccPairModM.zero_of_tchM
#print axioms LibAccPairModM.emb_blkM
#print axioms LibAccPairModM.c2_awM
#print axioms LibAccPairModM.pair_touchM
#print axioms LibAccPairModM.bv_embM
#print axioms LibAccPairModM.term_valM
#print axioms LibAccPairModM.row_valM
#print axioms LibAccPairModM.fk_valM
#print axioms LibAccPairModM.fk_embM
#print axioms LibAccPairModM.dep2_fkM
#print axioms LibAccPairModM.dep2_fkFM
#print axioms LibAccPairModM.tch_le_faninM
#print axioms LibAccPairModM.dep2_fkWM
