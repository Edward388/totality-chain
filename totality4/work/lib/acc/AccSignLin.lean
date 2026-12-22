import lib.acc.AccSegSum
/-
  lib/acc/AccSignLin.lean — T46 shared library, P vs NP cell 5' (round 355, wall W58: linear lower bound, piece G4b).
  Depth-2 MOD_6 formulas computing MOD_5 need linearly many gates. For a general depth-2 MOD_6 formula on n bits with
  s bottom gates (ComputesGT: gates w · f(Σ a_j x_j mod 6), any top function F) and any L with 6^L · 6^s < 7^L and
  4 L ≤ n, contradiction (lin_mod5). Proof: in each of four segments of L bits, AccSumMask.two_masks gives masks
  m1, m2 with equal form sums mod 6 and counts different mod 5; the signed block of the segment is m1 ∖ m2 (literal u)
  and m2 ∖ m1 (literal ¬u), all other bits 0 (Ek, pk); AccSegSum turns the mask facts into the hypotheses of
  AccSignMod5.sign_mod5. Since 6^L · 6^s < 7^L holds for L ≥ 11.63 s + 1, s ≥ (n/4 − 1)/11.63: s = Ω(n).
    B, Ek, pk, pow6_pos, ble_lt, at_seg, E_seg, p_seg, E_out, sel_P, sel_N, lin_mod5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSignLin
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (fibN)
open LibAccCompress (winS dvL)
open LibAccKillT (dv_lt)
open LibAccGenWin (gA)
open LibAccTopGen (ComputesGT)
open LibAccSignBlk (aP aN)
open LibAccSignMod5 (BG sign_mod5)
open LibAccSumMask (sumM cntM two_masks)
open LibAccSegSum (sw_coef vl len_vl nthB sumM_sw cntM_sw bal6 sz5 seg_fib)

/-- mask bit of position j (segment j / L, offset j mod L). -/
def B (M : Nat → List Bool) (L j : Nat) : Bool := nthB (M (dv L j)) (md L j)

/-- chosen bits: exactly one of the two masks, inside the first four segments. -/
def Ek (M1 M2 : Nat → List Bool) (L j : Nat) : Bool := cond (Nat.ble (L * 4) j) false (xor (B M1 L j) (B M2 L j))

/-- negative literals: in m2 but not m1. -/
def pk (M1 M2 : Nat → List Bool) (L j : Nat) : Bool := cond (Nat.ble (L * 4) j) false (B M2 L j && !B M1 L j)

theorem pow6_pos : ∀ s, 0 < 6 ^ s
  | 0 => Nat.succ_pos 0
  | s + 1 => Nat.mul_pos (pow6_pos s) (by decide)

theorem ble_lt (L g t : Nat) (hg : g < 4) (ht : t < L) : Nat.ble (L * 4) (L * g + t) = false := by
  cases q : Nat.ble (L * 4) (L * g + t)
  · rfl
  · have h1 := Nat.le_of_ble_eq_true q
    have h2 : L * g + t < L * 4 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (by rw [show L * g + L = L * (g + 1) by lib_nat]; exact Nat.mul_le_mul_left L hg)
    exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)

theorem at_seg (M : Nat → List Bool) (L g t : Nat) (ht : t < L) : B M L (L * g + t) = nthB (M g) t := by
  have q := md_unique ht (rfl : L * g + t = L * g + t)
  show nthB (M (dv L (L * g + t))) (md L (L * g + t)) = _
  rw [q.1, q.2]

theorem E_seg (M1 M2 : Nat → List Bool) (L g t : Nat) (hg : g < 4) (ht : t < L) :
    Ek M1 M2 L (L * g + t) = xor (nthB (M1 g) t) (nthB (M2 g) t) := by
  show cond (Nat.ble (L * 4) (L * g + t)) false (xor (B M1 L (L * g + t)) (B M2 L (L * g + t))) = _
  rw [ble_lt L g t hg ht, at_seg M1 L g t ht, at_seg M2 L g t ht]; rfl

theorem p_seg (M1 M2 : Nat → List Bool) (L g t : Nat) (hg : g < 4) (ht : t < L) :
    pk M1 M2 L (L * g + t) = (nthB (M2 g) t && !nthB (M1 g) t) := by
  show cond (Nat.ble (L * 4) (L * g + t)) false (B M2 L (L * g + t) && !B M1 L (L * g + t)) = _
  rw [ble_lt L g t hg ht, at_seg M1 L g t ht, at_seg M2 L g t ht]; rfl

theorem E_out (M1 M2 : Nat → List Bool) (L t : Nat) : Ek M1 M2 L (L * 4 + t) = false := by
  show cond (Nat.ble (L * 4) (L * 4 + t)) false _ = false
  rw [Nat.ble_eq_true_of_le (Nat.le_add_right _ t)]; rfl

theorem sel_P (f : Nat → Nat) (b1 b2 : Nat → Bool) : ∀ L,
    sw (fun t => cond (b2 t && !b1 t) (f t) 0) (fun t => xor (b1 t) (b2 t)) L = sw f (fun t => b2 t && !b1 t) L
  | 0 => rfl
  | L + 1 => by
    show sw (fun t => cond (b2 t && !b1 t) (f t) 0) (fun t => xor (b1 t) (b2 t)) L
        + cond (xor (b1 L) (b2 L)) (cond (b2 L && !b1 L) (f L) 0) 0
      = sw f (fun t => b2 t && !b1 t) L + cond (b2 L && !b1 L) (f L) 0
    rw [sel_P f b1 b2 L]
    cases b1 L <;> cases b2 L <;> rfl

theorem sel_N (f : Nat → Nat) (b1 b2 : Nat → Bool) : ∀ L,
    sw (fun t => cond (b2 t && !b1 t) 0 (f t)) (fun t => xor (b1 t) (b2 t)) L = sw f (fun t => b1 t && !b2 t) L
  | 0 => rfl
  | L + 1 => by
    show sw (fun t => cond (b2 t && !b1 t) 0 (f t)) (fun t => xor (b1 t) (b2 t)) L
        + cond (xor (b1 L) (b2 L)) (cond (b2 L && !b1 L) 0 (f L)) 0
      = sw f (fun t => b1 t && !b2 t) L + cond (b1 L && !b2 L) (f L) 0
    rw [sel_N f b1 b2 L]
    cases b1 L <;> cases b2 L <;> rfl

theorem win_P (M1 M2 : Nat → List Bool) (L g : Nat) (hg : g < 4) (a : Nat → Nat) :
    winS L (Ek M1 M2 L) (aP (pk M1 M2 L) a) g = sw (fun t => a (L * g + t)) (fun t => nthB (M2 g) t && !nthB (M1 g) t) L := by
  show sw (fun t => cond (pk M1 M2 L (L * g + t)) (a (L * g + t)) 0) (fun t => Ek M1 M2 L (L * g + t)) L = _
  rw [sw_coef _ (fun t => cond (nthB (M2 g) t && !nthB (M1 g) t) (a (L * g + t)) 0) _ L
      (fun t ht => by rw [p_seg M1 M2 L g t hg ht]),
    LibAccMod2Affine.sw_congr _ _ (fun t => xor (nthB (M1 g) t) (nthB (M2 g) t)) L (fun t ht => E_seg M1 M2 L g t hg ht)]
  exact sel_P (fun t => a (L * g + t)) (fun t => nthB (M1 g) t) (fun t => nthB (M2 g) t) L

theorem win_N (M1 M2 : Nat → List Bool) (L g : Nat) (hg : g < 4) (a : Nat → Nat) :
    winS L (Ek M1 M2 L) (aN (pk M1 M2 L) a) g = sw (fun t => a (L * g + t)) (fun t => nthB (M1 g) t && !nthB (M2 g) t) L := by
  show sw (fun t => cond (pk M1 M2 L (L * g + t)) 0 (a (L * g + t))) (fun t => Ek M1 M2 L (L * g + t)) L = _
  rw [sw_coef _ (fun t => cond (nthB (M2 g) t && !nthB (M1 g) t) 0 (a (L * g + t))) _ L
      (fun t ht => by rw [p_seg M1 M2 L g t hg ht]),
    LibAccMod2Affine.sw_congr _ _ (fun t => xor (nthB (M1 g) t) (nthB (M2 g) t)) L (fun t ht => E_seg M1 M2 L g t hg ht)]
  exact sel_N (fun t => a (L * g + t)) (fun t => nthB (M1 g) t) (fun t => nthB (M2 g) t) L

/-- the facts two_masks gives for one segment. -/
def SegOK (Gs : List BG) (L g : Nat) (m1 m2 : List Bool) : Prop :=
  m1.length = L ∧ m2.length = L ∧
    (∀ i, i < Gs.length → md 6 (sumM i (vl Gs.length (gA Gs) (L * g) L) m1)
      = md 6 (sumM i (vl Gs.length (gA Gs) (L * g) L) m2)) ∧ md 5 (cntM m1) ≠ md 5 (cntM m2)

theorem seg_ok (Gs : List BG) (L g : Nat) (hL : 6 ^ L * 6 ^ Gs.length < 7 ^ L) :
    ∃ m1 m2, SegOK Gs L g m1 m2 := by
  have h : 6 ^ (vl Gs.length (gA Gs) (L * g) L).length * 6 ^ Gs.length < 7 ^ (vl Gs.length (gA Gs) (L * g) L).length := by
    rw [len_vl]; exact hL
  match two_masks Gs.length _ h with
  | ⟨m1, m2, l1, l2, hs, hc⟩ =>
    exact ⟨m1, m2, l1.trans (len_vl _ _ L _), l2.trans (len_vl _ _ L _), hs, hc⟩

def pick (a b c d : List Bool) (g : Nat) : List Bool :=
  cond (Nat.beq g 0) a (cond (Nat.beq g 1) b (cond (Nat.beq g 2) c d))

theorem pick_ok (Gs : List BG) (L : Nat) (a1 a2 b1 b2 c1 c2 d1 d2 : List Bool)
    (ha : SegOK Gs L 0 a1 a2) (hb : SegOK Gs L 1 b1 b2) (hc : SegOK Gs L 2 c1 c2) (hd : SegOK Gs L 3 d1 d2) :
    ∀ g, g < 4 → SegOK Gs L g (pick a1 b1 c1 d1 g) (pick a2 b2 c2 d2 g)
  | 0, _ => ha
  | 1, _ => hb
  | 2, _ => hc
  | 3, _ => hd
  | k + 4, h => absurd h (fun q => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 4 < 0 + 4 from q)))

/-- **Depth-2 MOD_6 formulas with s bottom gates (any top) do not compute MOD_5 on n ≥ 4 L bits when
  6^L · 6^s < 7^L; so s = Ω(n).** -/
theorem lin_mod5 (Gs : List BG) (L n : Nat) (hL : 6 ^ L * 6 ^ Gs.length < 7 ^ L) (hn : L * 4 ≤ n)
    (F : Nat → Bool) (w0 : Nat) (hc : ComputesGT n F w0 Gs) : False := by
  have Lpos : 0 < L := by
    cases L with
    | zero =>
      have h1 : 6 ^ Gs.length < 1 := by
        have t : 6 ^ 0 * 6 ^ Gs.length < 7 ^ 0 := hL
        rw [Nat.pow_zero, Nat.one_mul] at t; exact t
      exact absurd (Nat.lt_of_lt_of_le h1 (pow6_pos Gs.length)) (Nat.lt_irrefl _)
    | succ k => exact Nat.succ_pos k
  match seg_ok Gs L 0 hL, seg_ok Gs L 1 hL, seg_ok Gs L 2 hL, seg_ok Gs L 3 hL, Nat.le.dest hn with
  | ⟨a1, a2, ha⟩, ⟨b1, b2, hb⟩, ⟨c1, c2, hcc⟩, ⟨d1, d2, hd⟩, ⟨e, he⟩ =>
    have ok := pick_ok Gs L a1 a2 b1 b2 c1 c2 d1 d2 ha hb hcc hd
    apply sign_mod5 (Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) (fun j => dv L j)
      (pk (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L) n 4 (Nat.le_refl 4) ?_ Gs F w0 hc ?_ ?_
    · intro j _ hj
      apply dv_lt L Lpos j 4
      cases q : Nat.ble (L * 4) j
      · match Nat.lt_or_ge j (L * 4) with
        | .inl l => exact l
        | .inr l => rw [Nat.ble_eq_true_of_le l] at q; exact absurd q (by decide)
      · have z : Ek (pick a1 b1 c1 d1) (pick a2 b2 c2 d2) L j = false := by
          show cond (Nat.ble (L * 4) j) false _ = false; rw [q]; rfl
        rw [z] at hj; exact absurd hj (by decide)
    · intro i hi g hg
      rw [← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
        win_N _ _ L g hg]
      have o := ok g hg
      have s6 := o.2.2.1 i hi
      rw [sumM_sw Gs.length (gA Gs) i hi L (L * g) _ o.1, sumM_sw Gs.length (gA Gs) i hi L (L * g) _ o.2.1] at s6
      exact bal6 _ _ _ L s6
    · intro g hg
      rw [← he, seg_fib L 4 e _ (E_out _ _ L) _ g hg, seg_fib L 4 e _ (E_out _ _ L) _ g hg, win_P _ _ L g hg,
        win_N _ _ L g hg]
      have o := ok g hg
      have c5 := o.2.2.2
      rw [cntM_sw L _ o.1, cntM_sw L _ o.2.1] at c5
      exact sz5 _ _ L c5

end LibAccSignLin

#print axioms LibAccSignLin.pow6_pos
#print axioms LibAccSignLin.ble_lt
#print axioms LibAccSignLin.at_seg
#print axioms LibAccSignLin.E_seg
#print axioms LibAccSignLin.p_seg
#print axioms LibAccSignLin.E_out
#print axioms LibAccSignLin.sel_P
#print axioms LibAccSignLin.sel_N
#print axioms LibAccSignLin.win_P
#print axioms LibAccSignLin.win_N
#print axioms LibAccSignLin.seg_ok
#print axioms LibAccSignLin.pick_ok
#print axioms LibAccSignLin.lin_mod5
