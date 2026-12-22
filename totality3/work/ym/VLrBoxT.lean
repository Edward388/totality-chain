/-
  ym/VLrBoxT — T45, G78m 6f-A′-2c: the heat-lr difference TT(n) ≥ 0 for every n in one large box.
  Parameters Cx (VLrBaseB), a crossover index k with k(1 − Q) ≤ 1 ≤ (k + 1)(1 − Q), and the window facts Wd for every r' ≥ R0:
    s_up, s_lo   k(1 − Q) ≤ 1 ⇒ k·s ≤ 1 + s,   1 ≤ k(1 − Q) ⇒ 1 + s ≤ k·s
    box_split    L ≥ n + 6 + R0 is p + 5 + (r' + 1) with n = 2p or 2p + 1 and r' ≥ R0
    conc_at      0 ≤ DD at n when n·s ≤ 1 (VGgConc for n = 0, VGgWide for n ≥ 1)
    end_at       II(n) ≤ 0 when 1 ≤ n·s ≤ 1 + 2s (VLrEndM, VLrEnd)
    box_tt       **0 ≤ TT(cc_L)(n) for every n and every L ≥ k + 7 + R0**
  Lean 4 core only, no axioms.
-/
import ym.VLrBaseB
import ym.VLrSeq
import ym.VLrEndM
import ym.VLrEnd
import ym.VLrHalf
import ym.VQChunk

namespace VLrBoxT

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VLrRec VBoxRec VGgCore VLrBaseB

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## the index conditions -/

theorem dr (Q r s : R) (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s) : K.mul (K.add K.one (K.neg Q)) r = s := by
  rw [show K.mul (K.add K.one (K.neg Q)) r = K.add r (K.neg (K.mul Q r)) by lib_ring, hr, hrs]
  lib_ring

theorem s_up (Q r s m : R) (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s) (r0 : O.le K.zero r)
    (h : O.le (K.mul m (K.add K.one (K.neg Q))) K.one) : O.le (K.mul m s) (K.add K.one s) := by
  refine lby K O _ _ _ (O.mul_nonneg _ _ r0 (VHPart.le_sub K O _ _ h)) ?_
  rw [show K.mul r (K.add K.one (K.neg (K.mul m (K.add K.one (K.neg Q))))) = K.add r (K.neg (K.mul m (K.mul (K.add K.one (K.neg Q)) r))) by lib_ring,
    dr K Q r s hr hrs, hrs]

theorem s_lo (Q r s m : R) (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s) (r0 : O.le K.zero r)
    (h : O.le K.one (K.mul m (K.add K.one (K.neg Q)))) : O.le (K.add K.one s) (K.mul m s) := by
  refine lby K O _ _ _ (O.mul_nonneg _ _ r0 (VHPart.le_sub K O _ _ h)) ?_
  rw [show K.mul r (K.add (K.mul m (K.add K.one (K.neg Q))) (K.neg K.one)) = K.add (K.mul m (K.mul (K.add K.one (K.neg Q)) r)) (K.neg r) by lib_ring,
    dr K Q r s hr hrs, hrs]

/-- a·s ≤ 1 gives a·w ≤ 3 -/
theorem num3 (h1 : O.le K.zero K.one) (a s w : R) (hs : O.le K.zero s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (ew : w = K.mul s (K.add s (cN K 2))) (h : O.le (K.mul a s) K.one) : O.le (K.mul a w) (cN K 3) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ hs (c 2)) (VHPart.le_sub K O _ _ h)) (VHPart.le_sub K O _ _ hs9)) (O.mul_nonneg _ _ (c 8) hs)) ?_
  rw [ew]
  unfold cN
  ring_z

/-- a·s ≤ 1 + 2s gives a·w ≤ 3 -/
theorem num3' (h1 : O.le K.zero K.one) (a s w : R) (hs : O.le K.zero s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (ew : w = K.mul s (K.add s (cN K 2))) (h : O.le (K.mul a s) (K.add K.one (K.mul (cN K 2) s))) : O.le (K.mul a w) (cN K 3) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have u := VHPart.le_sub K O _ _ hs9
  refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ hs (c 2)) (VHPart.le_sub K O _ _ h)) u) (O.mul_nonneg _ _ (c 2) hs))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) hs) u)) (O.mul_nonneg _ _ (c 16) (O.mul_nonneg _ _ hs hs))) ?_
  rw [ew]
  unfold cN
  ring_z

/-- a·s ≤ 1 gives 5a·y ≤ 29 + 5y, y = 2w + w² -/
theorem num29 (h1 : O.le K.zero K.one) (a s w : R) (hs : O.le K.zero s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (ew : w = K.mul s (K.add s (cN K 2))) (h : O.le (K.mul a s) K.one) :
    O.le (K.mul (K.mul (cN K 5) a) (K.add (K.mul (cN K 2) w) (K.mul w w)))
      (K.add (cN K 29) (K.mul (cN K 5) (K.add (K.mul (cN K 2) w) (K.mul w w)))) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have u := VHPart.le_sub K O _ _ hs9
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 5) (HeatGoodL.add_nn K O _ _ hs (c 2))) (HeatGoodL.add_nn K O _ _ (c 2) hw0))
    (VHPart.le_sub K O _ _ h)
  have t2 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 5) (O.mul_nonneg _ _ hw0 hw0)) (c 7)) (O.mul_nonneg _ _ (c 2) u)
  have t3 := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 3) hs) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 5) hs) (VHPart.le_sub K O _ _ hw1))
  refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ t1 (HeatGoodL.add_nn K O _ _ t2 t3)) ?_
  rw [ew]
  unfold cN
  ring_z

/-- 1 ≤ a·s gives 3 ≤ 2a·w -/
theorem num_lo (h1 : O.le K.zero K.one) (a s w : R) (hs : O.le K.zero s) (ew : w = K.mul s (K.add s (cN K 2)))
    (h : O.le K.one (K.mul a s)) : O.le (cN K 3) (K.mul (cN K 2) (K.mul a w)) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) (HeatGoodL.add_nn K O _ _ hs (c 2))) (VHPart.le_sub K O _ _ h)) (O.mul_nonneg _ _ (c 2) hs)) h1) ?_
  rw [ew]
  unfold cN
  ring_z

/-! ## boxes and windows -/

theorem box_split (n R0 L : Nat) (h : n + 6 + R0 ≤ L) :
    ∃ p r', (n = 2 * p ∨ n = 2 * p + 1) ∧ L = p + 5 + (r' + 1) ∧ R0 ≤ r' := by
  obtain ⟨t, ht⟩ := VQChunk.le_ex h
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    refine ⟨p, p + R0 + t, Or.inl hp, ?_, Nat.le_trans (Nat.le_add_left R0 p) (Nat.le_add_right _ t)⟩
    rw [ht, hp]; lib_nat
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    refine ⟨p, p + 1 + R0 + t, Or.inr hp, ?_, Nat.le_trans (Nat.le_add_left R0 (p + 1)) (Nat.le_add_right _ t)⟩
    rw [ht, hp]; lib_nat

section main
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q r s w : R) (C : Cx K O Q r s w) (R0 : Nat)
  (W : ∀ r', R0 ≤ r' → Wd K O Q s w r')

include h1 h10 F C W in
/-- **concavity at n when n·s ≤ 1** -/
theorem conc_at (n L : Nat) (hn : O.le (K.mul (cN K n) s) K.one) (hL : n + 6 + R0 ≤ L) :
    O.le K.zero (VLrConc.DD K Q (gg K Q L) w n) := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  obtain ⟨p, r', hp, hLe, hR⟩ := box_split n R0 L hL
  have Wr := W r' hR
  subst hLe
  cases n with
  | zero =>
    have y3 : O.le (K.mul (cN K (0 + 1)) (K.add (K.mul (cN K 2) w) (K.mul w w))) (cN K 3) := by
      have u := VHPart.le_sub K O _ _ hw1
      refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) u) (O.mul_nonneg _ _ hwp.1 u)) ?_
      unfold cN
      ring_z
    have z4 : O.le (K.mul (cN K 4) (K.mul (cN K 0) w)) (cN K 5) :=
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by
        show K.mul (cN K 4) (K.mul K.zero w) = K.zero
        generalize cN K 4 = f
        lib_ring)) (B2Box.cN_nn K O h1 5)
    have t0 : O.le K.zero (VGgTail.tau K Q (2 * (r' + 1) + 1)) :=
      O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (ThetaDup5.pw_nn K O Q C.hQ h1 _)
    have τ2 : O.le (K.mul (cN K 20000) (VGgTail.tau K Q (2 * (r' + 1) + 1))) (K.mul (K.mul w w) (K.mul w w)) :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 20000 60000 (by decide)) t0) Wr.hτ
    exact VGgConc.gg_conc K O h1 h10 F Q r s w C.hr C.hrs C.hs C.hs9 C.hw C.hw9 C.hQ C.hx10 0 p r' hp z4 y3 _ (Nat.le_refl _) Wr.hev τ2 Wr.hg
  | succ m =>
    exact VGgWide.gg_conc6 K O h1 h10 F Q r s w C.hr C.hrs C.hs C.hs9 C.hw C.hw9 C.hQ C.hx10 m p r' hp
      (num3 K O h1 _ s w C.hs.1 C.hs9 ew hn) (num29 K O h1 _ s w C.hs.1 C.hs9 hwp.1 hw1 ew hn) _ (Nat.le_refl _) Wr.hev Wr.hτ Wr.hg

include h1 h10 F C W in
/-- **the end condition II(n) ≤ 0 when 1 ≤ n·s ≤ 1 + 2s** -/
theorem end_at (n L : Nat) (hlo : O.le K.one (K.mul (cN K n) s)) (hhi : O.le (K.mul (cN K n) s) (K.add K.one (K.mul (cN K 2) s)))
    (hL : n + 6 + R0 ≤ L) : O.le (II K Q (gg K Q L) (cc K Q L) n) K.zero := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  have hL3 : n + 3 ≤ L := Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide) n) (Nat.le_add_right (n + 6) R0)) hL
  obtain ⟨p, r', hp, hLe, hR⟩ := box_split n R0 L hL
  have Wr := W r' hR
  obtain ⟨η, hη, hA, hA1, hV⟩ := wnd K O h1 h10 F Q r s w C r' Wr
  refine VLrEnd.ii_end K O h1 Q C.hQ L n hL3 (VLrSeq.kk_pos K O h1 h10 Q C.hQ hQ1 n).1 ?_
  subst hLe
  have hm := VGgWide.mm_le16 K O h1 w n hwp.1 (num3' K O h1 _ s w C.hs.1 C.hs9 ew hhi) C.hw9
  have near := VGgWide.near_all16 K O h1 h10 Q w η p (r' + 1) n hp C.hQ hQ1 hx0 hxw C.hx10 hw1 hwp hA hA1
    (Wr.hev _ (Nat.le_refl _)).1 (fun d _ => (Wr.hev (2 * (r' + 1) + 1 + d) (Nat.le_add_right _ d)).2.2)
    (fun d _ => (Wr.hev (2 * (r' + 1) + 1 + d) (Nat.le_add_right _ d)).2.1) hm Wr.hτ hη
  have m := VLrEndM.mom_end K O h1 h10 (cN K n) w (th3 K Q (2 * (r' + 1) + 1)) (AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1)) η
    (gg K Q (p + 5 + (r' + 1)) (n + 2)) (gg K Q (p + 5 + (r' + 1)) (n + 3)) (pwR K Q 2) hz (B2Box.cN_nn K O h1 n) hwp hw1 hA.1 hV
    (R2aAbs.leq K O _ _ hη) (num_lo K O h1 _ s w C.hs.1 ew hlo) (near 2 (by decide) (by decide)).2 (near 3 (by decide) (by decide)).1
  rw [cN_add K n 2, cN_add K n 1]
  exact m

theorem par (k n0 : Nat) (h : n0 = 0 ∨ n0 = 1) : ∃ M, n0 + 2 * M = k ∨ n0 + 2 * M = k + 1 := by
  cases halves k with
  | inl hk =>
    obtain ⟨i, hi⟩ := hk
    subst hi
    cases h with
    | inl e => subst e; exact ⟨i, Or.inl (Nat.zero_add _)⟩
    | inr e => subst e; exact ⟨i, Or.inr (Nat.add_comm _ _)⟩
  | inr hk =>
    obtain ⟨i, hi⟩ := hk
    subst hi
    cases h with
    | inl e => subst e; exact ⟨i + 1, Or.inr (Nat.zero_add _)⟩
    | inr e => subst e; exact ⟨i, Or.inl (Nat.add_comm _ _)⟩

include h1 h10 F C W in
/-- **every n in a large box** -/
theorem box_tt (k : Nat) (hk1 : O.le (K.mul (cN K k) (K.add K.one (K.neg Q))) K.one)
    (hk2 : O.le K.one (K.mul (cN K (k + 1)) (K.add K.one (K.neg Q)))) (L : Nat) (hL : k + 7 + R0 ≤ L) (n : Nat) :
    O.le K.zero (TT K Q (cc K Q L) n) := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  have r0 : O.le K.zero r := by rw [C.hrs]; exact HeatGoodL.add_nn K O _ _ h1 C.hs.1
  have d0 := VHPart.le_sub K O _ _ hQ1
  have hQp : YMChain.Pos K O Q := ⟨C.hQ, fun e => h10 (by
    have t := C.hr
    rw [e] at t
    rw [← t]
    lib_ring)⟩
  -- indices below the crossover
  have low : ∀ m, m + 1 ≤ k → O.le (K.mul (cN K m) s) K.one := fun m hm => by
    have a := s_up K O Q r s (cN K (m + 1)) C.hr C.hrs r0
      (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hm) d0) hk1)
    refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
    show K.add (K.add K.one s) (K.neg (K.mul (K.add K.one (cN K m)) s)) = _
    lib_ring
  have key : ∀ n0 : Nat, (n0 = 0 ∨ n0 = 1) → ∀ i, O.le K.zero (TT K Q (cc K Q L) (n0 + 2 * i)) := by
    intro n0 h0 i
    obtain ⟨M, hM⟩ := par k n0 h0
    have hle : n0 + 2 * M ≤ k + 1 := by
      cases hM with
      | inl e => rw [e]; exact Nat.le_succ k
      | inr e => rw [e]; exact Nat.le_refl _
    have hge : k ≤ n0 + 2 * M := by
      cases hM with
      | inl e => rw [e]; exact Nat.le_refl _
      | inr e => rw [e]; exact Nat.le_succ k
    have half : ∀ m, k ≤ m → O.le K.zero (TT K Q (cc K Q L) m) := fun m hm =>
      VLrHalf.tt_half K O h1 h10 Q C.hQ hQ1 L m
        (O.le_trans _ _ _ hk2 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hm)) d0))
    cases Nat.le_total i M with
    | inr hMi => exact half _ (Nat.le_trans hge (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) hMi) n0))
    | inl hiM =>
      -- the box r'' + 5 for the base conditions
      have hL6 : k + 1 + 6 + R0 ≤ L := by
        rw [show k + 1 + 6 + R0 = k + 7 + R0 by lib_nat]; exact hL
      obtain ⟨t, ht⟩ := VQChunk.le_ex hL
      have hLb : L = k + 2 + R0 + t + 1 + 4 := by rw [ht]; lib_nat
      have bs := base K O h1 h10 F Q r s w C (k + 2 + R0 + t)
        (W _ (Nat.le_trans (Nat.le_add_left R0 (k + 2)) (Nat.le_add_right _ t)))
      rw [← hLb] at bs
      have t00 := tt_zero K O h1 h10 Q C.hQ hQ1 (k + 1) hk2 L
      have ht0 : O.le K.zero (TT K Q (cc K Q L) n0) := by
        cases h0 with
        | inl e => rw [e]; exact t00
        | inr e => rw [e]; exact bs.1
      have hs0 : O.le K.zero (II K Q (gg K Q L) (cc K Q L) n0) := by
        cases h0 with
        | inl e => rw [e]; exact bs.2.1
        | inr e => rw [e]; exact bs.2.2
      -- the end index
      have elo : O.le K.one (K.mul (cN K (n0 + 2 * M)) s) := by
        have a := s_lo K O Q r s (cN K (k + 1)) C.hr C.hrs r0 hk2
        have b : O.le K.one (K.mul (cN K k) s) := by
          refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
          show K.add (K.mul (K.add K.one (cN K k)) s) (K.neg (K.add K.one s)) = _
          lib_ring
        exact O.le_trans _ _ _ b (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hge) C.hs.1)
      have ehi : O.le (K.mul (cN K (n0 + 2 * M)) s) (K.add K.one (K.mul (cN K 2) s)) := by
        have a := s_up K O Q r s (cN K k) C.hr C.hrs r0 hk1
        have b : O.le (K.mul (cN K (k + 1)) s) (K.add K.one (K.mul (cN K 2) s)) := by
          refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
          show _ = K.add (K.add K.one (K.mul (K.add K.one (K.add K.one K.zero)) s)) (K.neg (K.mul (K.add K.one (cN K k)) s))
          lib_ring
        exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hle) C.hs.1) b
      have hLe : n0 + 2 * M + 6 + R0 ≤ L :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hle 6) R0) hL6
      have hsM := end_at K O h1 h10 F Q r s w C R0 W (n0 + 2 * M) L elo ehi hLe
      have stp : ∀ a b, a + b ≤ M → n0 + 2 * a + 2 * b ≤ k + 1 := fun a b hab => by
        rw [show n0 + 2 * a + 2 * b = n0 + 2 * (a + b) by lib_nat]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) hab) n0) hle
      have hr : ∀ j, j < M → Rec K Q (gg K Q L) (cc K Q L) (n0 + 2 * j) ∧ Rec K Q (gg K Q L) (cc K Q L) (n0 + 2 * j + 1) := by
        intro j hj
        have a := stp j 1 hj
        have L3 : n0 + 2 * j + 1 + 2 ≤ L := by
          refine Nat.le_trans (Nat.succ_le_succ a) (Nat.le_trans ?_ hL)
          rw [show k + 7 + R0 = k + 1 + 1 + (5 + R0) by lib_nat]
          exact Nat.le_add_right _ _
        exact ⟨VBoxRec.rec K Q L _ (Nat.le_trans (Nat.le_succ _) L3), VBoxRec.rec K Q L _ L3⟩
      have hD : ∀ j, j + 1 < M → O.le K.zero (VLrConc.DD K Q (gg K Q L) w (n0 + 2 * j)) := by
        intro j hj
        have a := stp j 2 hj
        have a1 : n0 + 2 * j + 1 ≤ k := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_succ_le_succ a)
        refine conc_at K O h1 h10 F Q r s w C R0 W (n0 + 2 * j) L (low _ a1) ?_
        refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (Nat.le_succ _) a1) 6) R0) (Nat.le_trans ?_ hL)
        exact Nat.add_le_add_right (Nat.le_succ (k + 6)) R0
      exact VLrSeq.tt_nn K O h1 h10 F Q w hQp hQ1 (gg K Q L) (cc K Q L) n0 M hr hD ht0 hs0 (half _ hge) hsM i hiM
  cases halves n with
  | inl hn =>
    obtain ⟨i, hi⟩ := hn
    have a := key 0 (Or.inl rfl) i
    rw [Nat.zero_add] at a
    rw [hi]; exact a
  | inr hn =>
    obtain ⟨i, hi⟩ := hn
    have a := key 1 (Or.inr rfl) i
    rw [Nat.add_comm 1 (2 * i)] at a
    rw [hi]; exact a

end main

#print axioms VLrBoxT.s_up
#print axioms VLrBoxT.s_lo
#print axioms VLrBoxT.num3
#print axioms VLrBoxT.num29
#print axioms VLrBoxT.box_split
#print axioms VLrBoxT.conc_at
#print axioms VLrBoxT.end_at
#print axioms VLrBoxT.par
#print axioms VLrBoxT.box_tt

end VLrBoxT
