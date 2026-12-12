/-
  ym/DiagBandE — T45, G78m 6f-A′-2g, even n = 2p: band sums and the box (20Q ≤ 19).  Per diagonal c,
      BoxC p c a b = (2p+2)Q^{4p+3}·μ_{2c} Σ_{t<a} wgt(2p+2+2t, 2c) − (2p+1)·μ_{2c+1} Σ_{t<b} wgt(2p+3+2t, 2c+1),
  the box difference is BoxE q L = Σ_c BoxC (q+1) c (L−(p+c)) (L−(p+c+1)) and the band sum is
  BandE p T = Σ_c BoxC p c T T.
    pairTE_nn     the t-th pair of a diagonal is ≥ 0 for t ≥ 5 (DiagBandT.te0 / te1)
    diag_both, diag_pos, diag_chain   BoxC p c T T ≤ BoxC p c (T+r+1) (T+r) for T ≥ 5
    boxE_eq, band_mono, band_up, box_ge_band
    boxE_eventual   0 ≤ BandE (q+1) 5 ⇒ ∀ d, 0 ≤ BoxE q (2(q+1) + 6 + d)
    lr_even_head    0 ≤ BandE (q+1) 5 ⇒ the heat-lr inequality for n = 2(q+1) at every length L
  Lean 4 core only, no axioms.
-/
import ym.DiagBandT
import ym.DiagLR

namespace DiagBandE

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair
open DiagStep DiagSum DiagBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def pairTE (Q : R) (p c t : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c)))))
    (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))

def BoxC (Q : R) (p c a b : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
      (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) a))))
    (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) b))))

def BandE (Q : R) (p T : Nat) : R := QBinom.sumN K (fun c => BoxC K Q p c T T) (p + 1)

theorem pairTE_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c t : Nat) (hc : c ≤ p) (ht : 5 ≤ t) :
    O.le K.zero (pairTE K Q p c t) := by
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  obtain ⟨s, hs⟩ := Nat.le.dest ht
  subst hr; subst hs
  unfold pairTE
  rw [show 2 * (c + r) + 2 + 2 * (5 + s) = 2 * c + 2 * (r + 6 + s) by lib_nat, wgt_ff K Q (2 * c) (r + 6 + s),
    show 2 * (c + r) + 3 + 2 * (5 + s) = (2 * c + 1) + 2 * (r + 6 + s) by lib_nat,
    wgt_ff K Q (2 * c + 1) (r + 6 + s), HeatLRPair.mulS_two K (2 * c)]
  apply AltSum.le_sub K O
  have fb := ff_nn K O h1 Q hQ0 (r + 6 + s)
  cases c with
  | zero =>
    rw [show 2 * 0 + (r + 6 + s) = r + 6 + s by lib_nat, show 2 * 0 + 1 + (r + 6 + s) = r + 6 + s + 1 by lib_nat,
      show 0 + r = r by lib_nat]
    have e := O.mul_le_mul_right _ _ _ (DiagBandT.te0 K O h1 h10 Q hQ0 hQ1 h19 r s) fb
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ e (N0Close.le_eq K O _ _ ?_))
    · unfold Bp
      rw [cN_split K 2 (2 * r + 1) (2 * (2 * r + 1)) rfl]
      generalize cN K 2 = t; generalize cN K (2 * r + 1) = a; generalize FF K Q (r + 6 + s + 1) = x
      generalize FF K Q (r + 6 + s) = y; lib_ring
    · unfold Ap
      show _ = K.mul (cN K (2 * r + 2)) (K.mul (pwR K Q (4 * r + 3))
        (K.mul (FF K Q (r + 6 + s)) (FF K Q (r + 6 + s))))
      generalize cN K (2 * r + 2) = a; generalize pwR K Q (4 * r + 3) = u; generalize FF K Q (r + 6 + s) = y
      lib_ring
  | succ c =>
    have m2 : ∀ X, mulS K (2 * (c + 1)) X = K.mul (cN K 2) X := fun X => HeatLRPair.mulS_two K (2 * c + 1) X
    rw [m2]
    have t1 := DiagBandT.te1 K O h1 h10 Q hQ0 hQ1 h19 (c + 1 + r) (c + 5 + s)
    rw [show c + 1 + r + 2 + (c + 5 + s) = 2 * (c + 1) + (r + 6 + s) by lib_nat] at t1
    rw [show 2 * (c + 1) + 1 + (r + 6 + s) = 2 * (c + 1) + (r + 6 + s) + 1 by lib_nat]
    have e := O.mul_le_mul_right _ _ _ t1 fb
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ e (N0Close.le_eq K O _ _ ?_))
    · unfold Bp
      rw [cN_split K 2 (2 * (c + 1 + r) + 1) (2 * (2 * (c + 1 + r) + 1)) rfl]
      generalize cN K 2 = t; generalize cN K (2 * (c + 1 + r) + 1) = a
      generalize FF K Q (2 * (c + 1) + (r + 6 + s) + 1) = x; generalize FF K Q (r + 6 + s) = y; lib_ring
    · unfold Mp
      generalize cN K 2 = t; generalize cN K (2 * (c + 1 + r) + 2) = a; generalize pwR K Q (4 * (c + 1 + r) + 3) = u
      generalize FF K Q (2 * (c + 1) + (r + 6 + s)) = x; generalize FF K Q (r + 6 + s) = y; lib_ring

theorem diag_both (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c t : Nat) (hc : c ≤ p) (ht : 5 ≤ t) :
    O.le (BoxC K Q p c t t) (BoxC K Q p c (t + 1) (t + 1)) := by
  have hp := pairTE_nn K O h1 h10 Q hQ0 hQ1 h19 p c t hc ht
  have a := O.add_le_add _ _ _ _ (O.le_refl (BoxC K Q p c t t)) hp
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
  · generalize BoxC K Q p c t t = x; lib_ring
  · unfold BoxC pairTE
    show _ = K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) t)
          (wgt K Q (2 * p + 2 + 2 * t) (2 * c))))))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1)
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) t)
          (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))))))
    rw [mulS_add K, mulS_add K]
    generalize mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) t) = P0
    generalize mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c)) = P1
    generalize mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) t) = N0
    generalize mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) = N1
    generalize cN K (2 * p + 2) = a; generalize pwR K Q (4 * p + 3) = u; generalize cN K (2 * p + 1) = b
    lib_ring

theorem diag_pos (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (p c a b : Nat) (hc : c ≤ p) :
    O.le (BoxC K Q p c a b) (BoxC K Q p c (a + 1) b) := by
  have w0 : O.le K.zero (wgt K Q (2 * p + 2 + 2 * a) (2 * c)) :=
    HeatLRPair.wgt_nn K O h1 Q hQ0 _ _ (by obtain ⟨r, hr⟩ := Nat.le.dest hc; rw [← hr]; lib_nat_le)
  have inc := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (2 * p + 2))
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 (4 * p + 3)) (DiagAsmE.mulS_nn K O (2 * c) _ w0))
  have t := O.add_le_add _ _ _ _ (O.le_refl (BoxC K Q p c a b)) inc
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · generalize BoxC K Q p c a b = x; lib_ring
  · unfold BoxC
    show _ = K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) a)
          (wgt K Q (2 * p + 2 + 2 * a) (2 * c))))))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) b))))
    rw [mulS_add K]
    generalize mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) a) = P0
    generalize mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * a) (2 * c)) = P1
    generalize mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) b) = N0
    generalize cN K (2 * p + 2) = a'; generalize pwR K Q (4 * p + 3) = u; generalize cN K (2 * p + 1) = b'
    lib_ring

theorem diag_same (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c T : Nat) (hc : c ≤ p) (hT : 5 ≤ T) :
    ∀ r, O.le (BoxC K Q p c T T) (BoxC K Q p c (T + r) (T + r))
  | 0 => O.le_refl _
  | r + 1 => O.le_trans _ _ _ (diag_same h1 h10 Q hQ0 hQ1 h19 p c T hc hT r)
      (diag_both K O h1 h10 Q hQ0 hQ1 h19 p c (T + r) hc (Nat.le_trans hT (by lib_nat_le)))

theorem sum_le (f g : Nat → R) : ∀ n, (∀ c, c < n → O.le (f c) (g c)) →
    O.le (QBinom.sumN K f n) (QBinom.sumN K g n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.add_le_add _ _ _ _ (sum_le f g n (fun c hc => h c (Nat.le.step hc))) (h n (Nat.le_refl _))

theorem boxE_eq (Q : R) (q L : Nat) :
    BoxE K Q q L = QBinom.sumN K (fun c => BoxC K Q (q + 1) c (L - (q + 1 + c)) (L - (q + 1 + c + 1))) (q + 1 + 1) := by
  unfold BoxC
  rw [QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul, sumN_negmul K]
  rfl

theorem band_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p T : Nat) (hT : 5 ≤ T) :
    O.le (BandE K Q p T) (BandE K Q p (T + 1)) :=
  sum_le K O _ _ (p + 1) (fun c hc => diag_both K O h1 h10 Q hQ0 hQ1 h19 p c T (Nat.le_of_lt_succ hc) hT)

theorem band_up (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p : Nat) : ∀ d, O.le (BandE K Q p 5) (BandE K Q p (5 + d))
  | 0 => O.le_refl _
  | d + 1 => O.le_trans _ _ _ (band_up h1 h10 Q hQ0 hQ1 h19 p d)
      (band_mono K O h1 h10 Q hQ0 hQ1 h19 p (5 + d) (by lib_nat_le))

theorem box_ge_band (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q T : Nat) (hT : 5 ≤ T) :
    O.le (BandE K Q (q + 1) T) (BoxE K Q q (2 * (q + 1) + 1 + T)) := by
  rw [boxE_eq K Q q]
  unfold BandE
  apply sum_le K O
  intro c hc
  obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_lt_succ hc)
  have e1 : 2 * (q + 1) + 1 + T - (q + 1 + c) = T + r + 1 := by
    rw [show 2 * (q + 1) + 1 + T = (q + 1 + c) + (T + r + 1) by rw [← hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have e2 : 2 * (q + 1) + 1 + T - (q + 1 + c + 1) = T + r := by
    rw [show 2 * (q + 1) + 1 + T = (q + 1 + c + 1) + (T + r) by rw [← hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  show O.le (BoxC K Q (q + 1) c T T) (BoxC K Q (q + 1) c (2 * (q + 1) + 1 + T - (q + 1 + c))
    (2 * (q + 1) + 1 + T - (q + 1 + c + 1)))
  rw [e1, e2]
  have hcp : c ≤ q + 1 := Nat.le_of_lt_succ hc
  exact O.le_trans _ _ _ (diag_same K O h1 h10 Q hQ0 hQ1 h19 (q + 1) c T hcp hT r)
    (diag_pos K O h1 Q hQ0 (q + 1) c (T + r) (T + r) hcp)

theorem boxE_eventual (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q : Nat)
    (hH : O.le K.zero (BandE K Q (q + 1) 5)) : ∀ d, O.le K.zero (BoxE K Q q (2 * (q + 1) + 6 + d)) := by
  intro d
  have b := box_ge_band K O h1 h10 Q hQ0 hQ1 h19 q (5 + d) (by lib_nat_le)
  rw [show 2 * (q + 1) + 1 + (5 + d) = 2 * (q + 1) + 6 + d by lib_nat] at b
  exact O.le_trans _ _ _ hH (O.le_trans _ _ _ (band_up K O h1 h10 Q hQ0 hQ1 h19 (q + 1) d) b)

/-- **even n = 2(q+1): the heat-lr inequality at every length L, given the finite head BandE (q+1) 5 ≥ 0** -/
theorem lr_even_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q : Nat)
    (hH : O.le K.zero (BandE K Q (q + 1) 5)) (L : Nat) :
    O.le (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1) + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1))) (pwR K (K.mul Q Q) 2))))) :=
  DiagLR.lr_even K O h1 h10 Q hQ0 hQne hQ1 h19 q (2 * (q + 1) + 6)
    (boxE_eventual K O h1 h10 Q hQ0 hQ1 h19 q hH) L

end DiagBandE

#print axioms DiagBandE.pairTE_nn
#print axioms DiagBandE.diag_both
#print axioms DiagBandE.diag_pos
#print axioms DiagBandE.diag_same
#print axioms DiagBandE.sum_le
#print axioms DiagBandE.boxE_eq
#print axioms DiagBandE.band_mono
#print axioms DiagBandE.band_up
#print axioms DiagBandE.box_ge_band
#print axioms DiagBandE.boxE_eventual
#print axioms DiagBandE.lr_even_head
