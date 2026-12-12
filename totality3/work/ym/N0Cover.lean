/-
  ym/N0Cover — T45, G78m 6f-A′-1 (R_0 ≥ R_1, n = 0): for every 0 ≤ x < 1 the partial sums Σ_{m<J} pairT x m of the
  n = 0 coefficient are ≥ 0 for all large J.
    resc_lo       a ≤ Qx and a′Q ≤ aQ′ ⇒ a′ ≤ Q′x          (change of cell scale)
    small_of      10000x ≤ 7936 ⇒ 2x³ ≤ 1                  (region of N0Small.pair_small)
    ext_band      1036600 ≤ 1036800x ⇒ 64·9²·(1 − x) ≤ 1     (start of the integer bands)
    band_find     1 ≤ Q(1 − x), 64m²(1 − x) ≤ 1 ⇒ some band m′ ≥ m holds x   (search over m, fuel Q)
    n0_eventually 0 ≤ x ≤ 1, 1 ≤ Q(1 − x) ⇒ ∃ J, ∀ d, 0 ≤ sumT x (J + d)
  Regions: x ≤ 0.7936 (N0Small), [0.7936, 0.9502] (PairCells), [0.9502, 0.9997] (N0CellE), [0.9997, 1 − 1/5184]
  (N0CellF), 1 − x ≤ 1/5184 (N0BandM, bands m ≥ 9).
  Lean 4 core only, no axioms.
-/
import ym.N0BandM
import ym.N0CellF
import ym.PairCells

namespace N0Cover

open YMChain LinkIntegral SU2Char N0Small

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem resc_lo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a Q a' Q' : Nat) (hQ : 1 ≤ Q)
    (hn : a' * Q ≤ a * Q') (h : O.le (cN K a) (K.mul (cN K Q) x)) : O.le (cN K a') (K.mul (cN K Q') x) := by
  have cQ := N0CellD.one_le_cN K O h1 Q hQ
  apply O.pos_cancel _ _ (cN K Q) (O.le_trans _ _ _ h1 cQ) (N0CellD.ne_of_one_le K O h1 h10 _ cQ)
  have m := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 Q') h
  have n := SU2CharExp.cN_mono K O h1 _ _ hn
  rw [SU2CharExp.cN_mul K a' Q, SU2CharExp.cN_mul K a Q'] at n
  refine O.le_trans _ _ _ n (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_)))
  · generalize cN K a = p; generalize cN K Q' = q; lib_ring
  · generalize cN K Q = p; generalize cN K Q' = q; lib_ring

theorem small_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hu : O.le (K.mul (cN K 10000) x) (cN K 7936)) : O.le (K.add (pwR K x 3) (pwR K x 3)) K.one := by
  have b := N0BandM.pw_base K O h1 _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 10000) hx0) hu 3
  have c := N0CellD.one_le_cN K O h1 1000000000000 (by decide)
  apply O.pos_cancel _ _ (cN K 1000000000000) (O.le_trans _ _ _ h1 c) (N0CellD.ne_of_one_le K O h1 h10 _ c)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ b b)
    (O.le_trans _ _ _ (N0Close.le_eq K O _ (cN K 999620083712) ?_)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 999620083712 1000000000000 (by decide)) (N0Close.le_eq K O _ _ ?_))))
  · repeat rw [N0BandM.pwR_pw K]
    unfold SU2Char.cN; ring_z
  · rw [N0BandM.pwR_pw K]
    unfold SU2Char.cN; ring_z
  · generalize cN K 1000000000000 = c; lib_ring

theorem ext_band (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R)
    (he : O.le (cN K 1036600) (K.mul (cN K 1036800) x)) :
    O.le (K.mul (cN K (64 * 9 * 9)) (K.add K.one (K.neg x))) K.one := by
  have c := N0CellD.one_le_cN K O h1 200 (by decide)
  apply O.pos_cancel _ _ (cN K 200) (O.le_trans _ _ _ h1 c) (N0CellD.ne_of_one_le K O h1 h10 _ c)
  apply ThetaLow.le_of_sub K O
  exact O.le_trans _ _ _ (AltSum.le_sub K O _ _ he) (N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z))

/-- search for the band holding x -/
theorem band_find (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (Q : Nat) (hQ : O.le K.one (K.mul (cN K Q) (K.add K.one (K.neg x)))) : ∀ n m, 9 ≤ m → Q ≤ m + n →
    O.le (K.mul (cN K (64 * m * m)) (K.add K.one (K.neg x))) K.one →
    ∃ J, ∀ d, O.le K.zero (N0Split.sumT K x (J + d))
  | 0, m, hm, hq, hA => by
    refine ⟨N0BandM.Jb m, N0BandM.band_all K O h1 h10 x hx0 hx1 m hm hA ?_⟩
    have hn : Q ≤ 64 * (m + 1) * (m + 1) := Nat.le_trans hq (by lib_nat_le)
    exact O.le_trans _ _ _ hQ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hn) (AltSum.le_sub K O _ _ hx1))
  | n + 1, m, hm, hq, hA => by
    cases O.le_total (K.mul (cN K (64 * (m + 1) * (m + 1))) (K.add K.one (K.neg x))) K.one with
    | inl h =>
      have hq' : Q ≤ m + 1 + n := by rw [show m + 1 + n = m + (n + 1) by lib_nat]; exact hq
      exact band_find h1 h10 x hx0 hx1 Q hQ n (m + 1) (Nat.le_succ_of_le hm) hq' h
    | inr h => exact ⟨N0BandM.Jb m, N0BandM.band_all K O h1 h10 x hx0 hx1 m hm hA h⟩

/-- **6f-A′-1 (n = 0)**: for 0 ≤ x < 1 the n = 0 partial sums are eventually ≥ 0 -/
theorem n0_eventually (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (Q : Nat) (hQ : O.le K.one (K.mul (cN K Q) (K.add K.one (K.neg x)))) :
    ∃ J, ∀ d, O.le K.zero (N0Split.sumT K x (J + d)) := by
  cases O.le_total (K.mul (cN K 10000) x) (cN K 7936) with
  | inl hs =>
    refine ⟨0, ?_⟩
    have hp : ∀ d, O.le K.zero (pairT K x (0 + d)) := fun d =>
      N0Small.pair_small K O h1 x hx0 hx1 (small_of K O h1 h10 x hx0 hs) (0 + d)
    intro d
    exact PairCover.sumT_mono K O x 0 hp d
  | inr hs =>
    cases O.le_total (K.mul (cN K 10000) x) (cN K 9502) with
    | inl hm => exact ⟨11, PairCells.mid_cover K O h1 h10 x hx0 hx1 hs hm⟩
    | inr hm =>
      have hl2 := resc_lo K O h1 h10 x 9502 10000 95020 100000 (by decide) (by decide) hm
      cases O.le_total (K.mul (cN K 100000) x) (cN K 99970) with
      | inl hc => exact ⟨461, N0CellE.core2_cover K O h1 h10 x hx0 hx1 hl2 hc⟩
      | inr hc =>
        have hl3 := resc_lo K O h1 h10 x 99970 100000 1036488 1036800 (by decide) (by decide) hc
        cases O.le_total (K.mul (cN K 1036800) x) (cN K 1036600) with
        | inl he => exact ⟨576, N0CellF.ext_cover K O h1 h10 x hx0 hx1 hl3 he⟩
        | inr he =>
          exact band_find K O h1 h10 x hx0 hx1 Q hQ Q 9 (Nat.le_refl 9) (Nat.le_add_left Q 9) (ext_band K O h1 h10 x he)

end N0Cover

#print axioms N0Cover.resc_lo
#print axioms N0Cover.small_of
#print axioms N0Cover.ext_band
#print axioms N0Cover.band_find
#print axioms N0Cover.n0_eventually
