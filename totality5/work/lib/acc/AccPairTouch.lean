/-
  lib/acc/AccPairTouch.lean — T46 shared library, P vs NP cell 5' (round 473, wall W62a: every block pair needs a
  two-sided gate). Inputs in blocks of 6 consecutive positions (blk b j: j div 6 = b). If a depth-2 MOD_6 circuit
  (AccRowSig.C2) computes the inner product ipB of blocks b and c whenever all other inputs are 0 (emb), then some
  gate has a nonzero weight mod 6 in block b and in block c (pair_touch). Proof: otherwise no gate is two-sided after
  zeroing the weights outside the two blocks (aw, sw_on), so the row of y is fixed by one value mod 6 (row_sig); among
  the 7 row inputs 0, e_0, ..., e_5 two share it (php_eq), but their rows differ at the column e_(j-1) (ip_ev).
    blk, emb, aw, anyT, tch, ipB, uv, sw_on, anyT_true, anyT_false, ip_ev, ip_zero, blk_spec, zero_of_tch, emb_blk,
    c2_aw, pair_touch
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRowSig
import lib.acc.AccPhpEq
namespace LibAccPairTouch
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccRowSig (mixA aP C2 row_sig)

/-- block membership: j div 6 = b. -/
def blk (b j : Nat) : Bool := Nat.beq (dv 6 j) b

/-- the input with block b = y, block c = z, everything else 0. -/
def emb (b c : Nat) (y z : Nat → Bool) : Nat → Bool :=
  mixA (blk b) (fun j => y (md 6 j)) (fun j => blk c j && z (md 6 j))

/-- weights zeroed outside blocks b, c. -/
def aw (b c : Nat) (a : Nat → Nat) : Nat → Nat := fun j => cond (blk b j || blk c j) (a j) 0

def anyT (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => anyT p t || p t

/-- gate weights a touch block b. -/
def tch (a : Nat → Nat) (b : Nat) : Bool := anyT (fun t => !(Nat.beq (md 6 (a (6 * b + t))) 0)) 6

/-- inner product of the first N coordinates, mod 2. -/
def ipB (y z : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => xor (ipB y z t) (y t && z t)

/-- 0, e_0, ..., e_5. -/
def uv : Nat → Nat → Bool
  | 0 => fun _ => false
  | i + 1 => fun s => Nat.beq s i

theorem sw_on (a a' : Nat → Nat) (x : Nat → Bool) : ∀ L, (∀ j, j < L → x j = true → a j = a' j) → sw a x L = sw a' x L
  | 0, _ => rfl
  | L + 1, h => by
    show sw a x L + cond (x L) (a L) 0 = sw a' x L + cond (x L) (a' L) 0
    rw [sw_on a a' x L (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hx : x L
    · rfl
    · rw [h L (Nat.lt_succ_self L) hx]

theorem anyT_true (p : Nat → Bool) : ∀ N, anyT p N = true → ∃ t, t < N ∧ p t = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | N + 1, h => by
    cases h1 : anyT p N
    · have h2 : p N = true := by
        have w : (anyT p N || p N) = true := h
        rw [h1] at w; exact w
      exact ⟨N, Nat.lt_succ_self N, h2⟩
    · obtain ⟨t, ht, hp⟩ := anyT_true p N h1
      exact ⟨t, Nat.lt_succ_of_lt ht, hp⟩

theorem anyT_false (p : Nat → Bool) : ∀ N, anyT p N = false → ∀ t, t < N → p t = false
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | N + 1, h, t, ht => by
    have w : (anyT p N || p N) = false := h
    cases h1 : anyT p N
    · rw [h1] at w
      match Nat.lt_or_ge t N with
      | .inl l => exact anyT_false p N h1 t l
      | .inr g =>
        have e : t = N := Nat.le_antisymm (Nat.le_of_lt_succ ht) g
        rw [e]; exact w
    · rw [h1] at w; exact absurd w (fun e => Bool.noConfusion e)

theorem ip_ev (u : Nat) (z : Nat → Bool) : ∀ N, ipB (fun s => Nat.beq s u) z N = (Nat.blt u N && z u)
  | 0 => rfl
  | N + 1 => by
    show xor (ipB (fun s => Nat.beq s u) z N) (Nat.beq N u && z N) = (Nat.blt u (N + 1) && z u)
    rw [ip_ev u z N]
    match Nat.lt_or_ge u N with
    | .inl l =>
      rw [LibAccSignQ.blt_lt l, LibAccSignQ.blt_lt (Nat.lt_succ_of_lt l), LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]
      cases z u <;> rfl
    | .inr g =>
      match Nat.lt_or_ge N u with
      | .inl l2 =>
        obtain ⟨d, hd⟩ := Nat.le.dest l2
        have hu : u = N + (1 + d) := hd.symm.trans (Nat.add_assoc N 1 d)
        have e1 : Nat.blt u N = false := by rw [hu]; exact LibAccSignQ.blt_ge N (1 + d)
        have e2 : Nat.blt u (N + 1) = false := by rw [← hd]; exact LibAccSignQ.blt_ge (N + 1) d
        rw [e1, e2, LibAccMod2Affine.beq_ne (Nat.ne_of_lt l2)]
        rfl
      | .inr g2 =>
        have e : u = N := Nat.le_antisymm g2 g
        rw [e]
        have e1 : Nat.blt N N = false := LibAccSignQ.blt_ge N 0
        rw [e1, LibAccSignQ.blt_lt (Nat.lt_succ_self N), LibMod.beq_self N]
        cases z N <;> rfl

theorem ip_zero (z : Nat → Bool) : ∀ N, ipB (fun _ => false) z N = false
  | 0 => rfl
  | N + 1 => by show xor (ipB (fun _ => false) z N) false = false; rw [ip_zero z N]; rfl

theorem blk_spec {b j : Nat} (h : blk b j = true) : j = 6 * b + md 6 j := by
  have e : dv 6 j = b := LibMod.beq_true h
  have s := LibMod.spec 6 j
  rw [e] at s; exact s

theorem zero_of_tch (a : Nat → Nat) (b j : Nat) (ht : tch a b = false) (hj : blk b j = true) : md 6 (a j) = 0 := by
  have z := anyT_false _ 6 ht (md 6 j) (md_lt (by decide) j)
  have z2 : Nat.beq (md 6 (a (6 * b + md 6 j))) 0 = true := by
    cases q : Nat.beq (md 6 (a (6 * b + md 6 j))) 0
    · have w : (!Nat.beq (md 6 (a (6 * b + md 6 j))) 0) = false := z
      rw [q] at w; exact absurd w (fun e => Bool.noConfusion e)
    · rfl
  rw [← blk_spec hj] at z2
  exact LibMod.beq_true z2

theorem emb_blk (b c : Nat) (y z : Nat → Bool) (j : Nat) (h : emb b c y z j = true) : (blk b j || blk c j) = true := by
  cases hb : blk b j
  · have w : cond (blk b j) (y (md 6 j)) (blk c j && z (md 6 j)) = true := h
    rw [hb] at w
    cases hc : blk c j
    · rw [hc] at w; exact absurd w (fun e => Bool.noConfusion e)
    · rfl
  · rfl

theorem c2_aw (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat) (y z : Nat → Bool) :
    C2 n r a h T (emb b c y z) = C2 n r (fun g => aw b c (a g)) h T (emb b c y z) := by
  show T (md 6 (gsum (fun g => h g (md 6 (sw (a g) (emb b c y z) n))) r))
    = T (md 6 (gsum (fun g => h g (md 6 (sw (aw b c (a g)) (emb b c y z) n))) r))
  rw [gsum_congr _ (fun g => h g (md 6 (sw (aw b c (a g)) (emb b c y z) n))) r (fun g _ => by
    rw [sw_on (a g) (aw b c (a g)) _ n (fun j _ hx => by
      show a g j = cond (blk b j || blk c j) (a g j) 0
      rw [emb_blk b c y z j hx]; rfl)])]

/-- **Every block pair needs a gate touching both blocks.** -/
theorem pair_touch (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, C2 n r a h T (emb b c y z) = ipB y z 6) :
    ∃ g, g < r ∧ tch (a g) b = true ∧ tch (a g) c = true := by
  cases hk : anyT (fun g => tch (a g) b && tch (a g) c) r
  · exfalso
    have no2 := anyT_false _ r hk
    have hA : ∀ g, g < r → (!tch (a g) c) = true → ∀ j, j < n → blk b j = false → md 6 (aw b c (a g) j) = 0 := by
      intro g _ hg j _ hj
      show md 6 (cond (blk b j || blk c j) (a g j) 0) = 0
      rw [hj]
      cases hcj : blk c j
      · rfl
      · have tc : tch (a g) c = false := by
          cases q : tch (a g) c
          · rfl
          · rw [q] at hg; exact absurd hg (fun e => Bool.noConfusion e)
        exact zero_of_tch (a g) c j tc hcj
    have hB : ∀ g, g < r → tch (a g) c = true → ∀ j, j < n → blk b j = true → md 6 (aw b c (a g) j) = 0 := by
      intro g hgr hg j _ hj
      show md 6 (cond (blk b j || blk c j) (a g j) 0) = 0
      rw [hj]
      have tb : tch (a g) b = false := by
        have w := no2 g hgr
        rw [hg, Bool.and_true] at w; exact w
      exact zero_of_tch (a g) b j tb hj
    obtain ⟨i, j, hij, hj6, heq⟩ := LibAccPhpEq.php_eq 6
      (fun i => md 6 (gsum (fun g => cond (!tch (a g) c)
        (h g (md 6 (sw (aP (blk b) (aw b c (a g))) (fun t => uv i (md 6 t)) n))) 0) r))
      (fun i _ => md_lt (by decide) _)
    have rows := row_sig (blk b) n r (fun g => aw b c (a g)) h T (fun g => !tch (a g) c) (fun g => tch (a g) c)
      hA hB (fun t => uv i (md 6 t)) (fun t => uv j (md 6 t)) heq
      (fun g _ h1 h2 => by
        cases q : tch (a g) c
        · rw [q] at h1; exact absurd h1 (fun e => Bool.noConfusion e)
        · rw [q] at h2; exact absurd h2 (fun e => Bool.noConfusion e))
    match j, hij, hj6 with
    | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
    | j' + 1, hij', hj6' =>
      have r1 := rows (fun t => blk c t && Nat.beq (md 6 t) j')
      have e1 := (c2_aw n r a h T b c (uv i) (fun s => Nat.beq s j')).symm.trans
        ((hc (uv i) (fun s => Nat.beq s j')).symm.symm)
      have e2 := (c2_aw n r a h T b c (uv (j' + 1)) (fun s => Nat.beq s j')).symm.trans
        (hc (uv (j' + 1)) (fun s => Nat.beq s j'))
      have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') 6 = true := by
        show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') 6 = true
        rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_succ_le hj6'), LibMod.beq_self]; rfl
      have v1 : ipB (uv i) (fun s => Nat.beq s j') 6 = false := by
        match i, hij' with
        | 0, _ => exact ip_zero _ 6
        | i' + 1, hi =>
          show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') 6 = false
          rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
      have chain : ipB (uv i) (fun s => Nat.beq s j') 6 = ipB (uv (j' + 1)) (fun s => Nat.beq s j') 6 :=
        e1.symm.trans (r1.trans e2)
      rw [v1, v2] at chain
      exact absurd chain (fun e => Bool.noConfusion e)
  · obtain ⟨g, hg, hb⟩ := anyT_true _ r hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases q : tch (a g) b
      · rw [q] at hb; exact absurd hb (fun e => Bool.noConfusion e)
      · rfl
    · cases q : tch (a g) c
      · rw [q, Bool.and_false] at hb; exact absurd hb (fun e => Bool.noConfusion e)
      · rfl

end LibAccPairTouch

#print axioms LibAccPairTouch.sw_on
#print axioms LibAccPairTouch.anyT_true
#print axioms LibAccPairTouch.anyT_false
#print axioms LibAccPairTouch.ip_ev
#print axioms LibAccPairTouch.ip_zero
#print axioms LibAccPairTouch.blk_spec
#print axioms LibAccPairTouch.zero_of_tch
#print axioms LibAccPairTouch.emb_blk
#print axioms LibAccPairTouch.c2_aw
#print axioms LibAccPairTouch.pair_touch
