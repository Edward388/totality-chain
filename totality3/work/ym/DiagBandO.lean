/-
  ym/DiagBandO — T45, G78m 6f-A′-2g, odd n = 2p + 1: band sums and the box (20Q ≤ 19).  With
      SP p c a = μ_{2c+1} Σ_{t<a} wgt(2p+3+2t, 2c+1),   SN p c b = μ_{2c} Σ_{t<b} wgt(2(p+1)+2+2t, 2c),
      DC p c a b = (2p+3)Q^{4p+5}·SP p c a − (2p+2)·SN p (c+1) b,   N0 p d = (2p+2)·SN p 0 d,
      E0 p a b d = DC p 0 a b − N0 p d,   BandO p T = E0 p T T T + Σ_{c<p} DC p (c+1) T T,
  the box is BoxO p L = E0 p (L−(p+1)) (L−(p+2)) (L−(p+1)) + Σ_{c<p} DC p (c+1) (L−(p+c+2)) (L−(p+c+3)).
    pairO_nn     pos(c,t) against neg(c+1,t) is ≥ 0 for every t (DiagBandT.to1)
    tri_nn       on diagonal 0 the pair minus the lone neg(0,t) is ≥ 0 for t ≥ 5 (DiagBandT.to0a / to0b)
    dc_step, dc_drop, e0_step, e0_drop, band_mono, band_up, boxO_eq, box_ge_band
    boxO_eventual   0 ≤ BandO p 5 ⇒ ∀ d, 0 ≤ BoxO p (2p + 7 + d)
    lr_odd_head     0 ≤ BandO p 5 ⇒ the heat-lr inequality for n = 2p + 1 at every length L
  Lean 4 core only, no axioms.
-/
import ym.DiagBandE

namespace DiagBandO

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair
open DiagStep DiagSum DiagBox DiagOdd DiagOddBox

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def SP (Q : R) (p c a : Nat) : R :=
  mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) a)

def SN (Q : R) (p c b : Nat) : R :=
  mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) b)

def DC (Q : R) (p c a b : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (SP K Q p c a)))
    (K.neg (K.mul (cN K (2 * p + 2)) (SN K Q p (c + 1) b)))

def N0 (Q : R) (p d : Nat) : R := K.mul (cN K (2 * p + 2)) (SN K Q p 0 d)

def E0 (Q : R) (p a b d : Nat) : R := K.add (DC K Q p 0 a b) (K.neg (N0 K Q p d))

def BandO (Q : R) (p T : Nat) : R :=
  K.add (E0 K Q p T T T) (QBinom.sumN K (fun c => DC K Q p (c + 1) T T) p)

def pairO (Q : R) (p c t : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))
    (K.neg (K.mul (cN K (2 * p + 2)) (mulS K (2 * (c + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))))))

def n0t (Q : R) (p t : Nat) : R := K.mul (cN K (2 * p + 2)) (mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)))

theorem sp_succ (Q : R) (p c a : Nat) :
    SP K Q p c (a + 1) = K.add (SP K Q p c a) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * a) (2 * c + 1))) :=
  HeatLRPair.mulS_add K _ _ _

theorem sn_succ (Q : R) (p c b : Nat) :
    SN K Q p c (b + 1) = K.add (SN K Q p c b) (mulS K (2 * c) (wgt K Q (2 * (p + 1) + 2 + 2 * b) (2 * c))) :=
  HeatLRPair.mulS_add K _ _ _

theorem pairO_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c t : Nat) (hc : c ≤ p) :
    O.le K.zero (pairO K Q p c t) := by
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  subst hr
  unfold pairO
  have m2 : ∀ X, mulS K (2 * (c + 1)) X = K.mul (cN K 2) X := fun X => HeatLRPair.mulS_two K (2 * c + 1) X
  rw [show 2 * (c + r) + 3 + 2 * t = (2 * c + 1) + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * c + 1) (r + 1 + t),
    show 2 * (c + r + 1) + 2 + 2 * t = 2 * (c + 1) + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * (c + 1)) (r + 1 + t),
    HeatLRPair.mulS_two K (2 * c), m2, show 2 * (c + 1) + (r + 1 + t) = 2 * c + 1 + (r + 1 + t) + 1 by lib_nat]
  apply AltSum.le_sub K O
  have t1 := DiagBandT.to1 K O h1 h10 Q hQ0 hQ1 h19 (c + r) (c + t)
  rw [show c + r + 2 + (c + t) = 2 * c + 1 + (r + 1 + t) by lib_nat] at t1
  have fb := ff_nn K O h1 Q hQ0 (r + 1 + t)
  have e := O.mul_le_mul_right _ _ _ t1 fb
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ e (N0Close.le_eq K O _ _ ?_))
  · unfold Bodd
    rw [cN_split K 2 (2 * (c + r) + 2) (2 * (2 * (c + r) + 2)) rfl]
    generalize cN K 2 = t2; generalize cN K (2 * (c + r) + 2) = a
    generalize FF K Q (2 * c + 1 + (r + 1 + t) + 1) = x; generalize FF K Q (r + 1 + t) = y; lib_ring
  · unfold Modd
    generalize cN K 2 = t2; generalize cN K (2 * (c + r) + 3) = a; generalize pwR K Q (4 * (c + r) + 5) = u
    generalize FF K Q (2 * c + 1 + (r + 1 + t)) = x; generalize FF K Q (r + 1 + t) = y; lib_ring

theorem tri_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p t : Nat) (ht : 5 ≤ t) :
    O.le K.zero (K.add (pairO K Q p 0 t) (K.neg (n0t K Q p t))) := by
  obtain ⟨s, hs⟩ := Nat.le.dest ht
  subst hs
  have w1 : wgt K Q (2 * p + 3 + 2 * (5 + s)) (2 * 0 + 1) = K.mul (FF K Q (p + 7 + s)) (FF K Q (p + 6 + s)) := by
    rw [show 2 * p + 3 + 2 * (5 + s) = (2 * 0 + 1) + 2 * (p + 6 + s) by lib_nat, wgt_ff K Q (2 * 0 + 1) (p + 6 + s),
      show 2 * 0 + 1 + (p + 6 + s) = p + 7 + s by lib_nat]
  have w2 : wgt K Q (2 * (p + 1) + 2 + 2 * (5 + s)) (2 * (0 + 1)) = K.mul (FF K Q (p + 8 + s)) (FF K Q (p + 6 + s)) := by
    rw [show 2 * (p + 1) + 2 + 2 * (5 + s) = 2 * (0 + 1) + 2 * (p + 6 + s) by lib_nat,
      wgt_ff K Q (2 * (0 + 1)) (p + 6 + s), show 2 * (0 + 1) + (p + 6 + s) = p + 8 + s by lib_nat]
  have w3 : wgt K Q (2 * (p + 1) + 2 + 2 * (5 + s)) (2 * 0) = K.mul (FF K Q (p + 7 + s)) (FF K Q (p + 7 + s)) := by
    rw [show 2 * (p + 1) + 2 + 2 * (5 + s) = 2 * 0 + 2 * (p + 7 + s) by lib_nat,
      wgt_ff K Q (2 * 0) (p + 7 + s), show 2 * 0 + (p + 7 + s) = p + 7 + s by lib_nat]
  have m2 : ∀ X, mulS K (2 * (0 + 1)) X = K.mul (cN K 2) X := fun X => HeatLRPair.mulS_two K (2 * 0 + 1) X
  have m0 : ∀ X, mulS K (2 * 0) X = X := fun X => rfl
  unfold pairO n0t
  rw [w1, w2, w3, HeatLRPair.mulS_two K (2 * 0), m2, m0]
  have e1 := O.mul_le_mul_right _ _ _ (DiagBandT.to0b K O h1 h10 Q hQ0 hQ1 h19 p s) (ff_nn K O h1 Q hQ0 (p + 6 + s))
  have e2 := O.mul_le_mul_right _ _ _ (DiagBandT.to0a K O h1 h10 Q hQ0 hQ1 h19 p s) (ff_nn K O h1 Q hQ0 (p + 7 + s))
  have g := AltSum.le_sub K O _ _ (O.add_le_add _ _ _ _ e1 e2)
  refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
  unfold Bodd
  rw [cN_split K 2 (2 * p + 2) (2 * (2 * p + 2)) rfl, show p + 7 + s + 1 = p + 8 + s by lib_nat,
    show p + 6 + s + 1 = p + 7 + s by lib_nat, show cN K 2 = K.add K.one K.one by unfold cN; lib_ring]
  generalize cN K (2 * p + 2) = b; generalize cN K (2 * p + 3) = a; generalize pwR K Q (4 * p + 5) = u
  generalize FF K Q (p + 8 + s) = x8; generalize FF K Q (p + 7 + s) = x7; generalize FF K Q (p + 6 + s) = x6
  lib_ring

theorem dc_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c a : Nat) (hc : c ≤ p) :
    O.le (DC K Q p c a a) (DC K Q p c (a + 1) (a + 1)) := by
  have hp := pairO_nn K O h1 h10 Q hQ0 hQ1 h19 p c a hc
  have s := O.add_le_add _ _ _ _ (O.le_refl (DC K Q p c a a)) hp
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize DC K Q p c a a = x; lib_ring
  · unfold DC pairO
    rw [sp_succ K Q p c a, sn_succ K Q p (c + 1) a]
    generalize SP K Q p c a = x; generalize SN K Q p (c + 1) a = y
    generalize mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * a) (2 * c + 1)) = u
    generalize mulS K (2 * (c + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * a) (2 * (c + 1))) = v
    generalize cN K (2 * p + 3) = A; generalize pwR K Q (4 * p + 5) = w; generalize cN K (2 * p + 2) = B
    lib_ring

theorem dc_drop (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (p c a b : Nat) (hc : c ≤ p) :
    O.le (DC K Q p c a (b + 1)) (DC K Q p c a b) := by
  have w0 : O.le K.zero (wgt K Q (2 * (p + 1) + 2 + 2 * b) (2 * (c + 1))) :=
    HeatLRPair.wgt_nn K O h1 Q hQ0 _ _ (by obtain ⟨r, hr⟩ := Nat.le.dest hc; rw [← hr]; lib_nat_le)
  have inc := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (2 * p + 2)) (DiagAsmE.mulS_nn K O (2 * (c + 1)) _ w0)
  have s := O.add_le_add _ _ _ _ (O.le_refl (DC K Q p c a (b + 1))) inc
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize DC K Q p c a (b + 1) = x; lib_ring
  · unfold DC
    rw [sn_succ K Q p (c + 1) b]
    generalize SP K Q p c a = x; generalize SN K Q p (c + 1) b = y
    generalize mulS K (2 * (c + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * b) (2 * (c + 1))) = v
    generalize cN K (2 * p + 3) = A; generalize pwR K Q (4 * p + 5) = w; generalize cN K (2 * p + 2) = B
    lib_ring

theorem e0_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p a : Nat) (ha : 5 ≤ a) :
    O.le (E0 K Q p a a a) (E0 K Q p (a + 1) (a + 1) (a + 1)) := by
  have hp := tri_nn K O h1 h10 Q hQ0 hQ1 h19 p a ha
  have s := O.add_le_add _ _ _ _ (O.le_refl (E0 K Q p a a a)) hp
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize E0 K Q p a a a = x; lib_ring
  · unfold E0 DC N0 pairO n0t
    rw [sp_succ K Q p 0 a, sn_succ K Q p (0 + 1) a, sn_succ K Q p 0 a]
    generalize SP K Q p 0 a = x; generalize SN K Q p (0 + 1) a = y; generalize SN K Q p 0 a = z
    generalize mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * a) (2 * 0 + 1)) = u
    generalize mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * a) (2 * (0 + 1))) = v
    generalize mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * a) (2 * 0)) = v0
    generalize cN K (2 * p + 3) = A; generalize pwR K Q (4 * p + 5) = w; generalize cN K (2 * p + 2) = B
    lib_ring

theorem e0_drop (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (p a b d : Nat) :
    O.le (E0 K Q p a (b + 1) d) (E0 K Q p a b d) :=
  O.add_le_add _ _ _ _ (dc_drop K O h1 Q hQ0 p 0 a b (Nat.zero_le p)) (O.le_refl _)

theorem dc_same (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p c T : Nat) (hc : c ≤ p) :
    ∀ r, O.le (DC K Q p c T T) (DC K Q p c (T + r) (T + r))
  | 0 => O.le_refl _
  | r + 1 => O.le_trans _ _ _ (dc_same h1 h10 Q hQ0 hQ1 h19 p c T hc r)
      (dc_step K O h1 h10 Q hQ0 hQ1 h19 p c (T + r) hc)

theorem e0_same (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p T : Nat) (hT : 5 ≤ T) :
    ∀ r, O.le (E0 K Q p T T T) (E0 K Q p (T + r) (T + r) (T + r))
  | 0 => O.le_refl _
  | r + 1 => O.le_trans _ _ _ (e0_same h1 h10 Q hQ0 hQ1 h19 p T hT r)
      (e0_step K O h1 h10 Q hQ0 hQ1 h19 p (T + r) (Nat.le_trans hT (by lib_nat_le)))

theorem band_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p T : Nat) (hT : 5 ≤ T) :
    O.le (BandO K Q p T) (BandO K Q p (T + 1)) :=
  O.add_le_add _ _ _ _ (e0_step K O h1 h10 Q hQ0 hQ1 h19 p T hT)
    (DiagBandE.sum_le K O _ _ p (fun c hc => dc_step K O h1 h10 Q hQ0 hQ1 h19 p (c + 1) T hc))

theorem band_up (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p : Nat) : ∀ d, O.le (BandO K Q p 5) (BandO K Q p (5 + d))
  | 0 => O.le_refl _
  | d + 1 => O.le_trans _ _ _ (band_up h1 h10 Q hQ0 hQ1 h19 p d)
      (band_mono K O h1 h10 Q hQ0 hQ1 h19 p (5 + d) (by lib_nat_le))

theorem boxO_eq (Q : R) (p L : Nat) :
    BoxO K Q p L = K.add (K.add (DC K Q p 0 (L - (p + 0 + 1)) (L - (p + 1 + (0 + 1)))) (K.neg (N0 K Q p (L - (p + 1 + 0)))))
      (QBinom.sumN K (fun c => DC K Q p (c + 1) (L - (p + (c + 1) + 1)) (L - (p + 1 + (c + 1 + 1)))) p) := by
  have e1 : QBinom.sumN K (posO K Q p L) (p + 1)
      = K.add (SP K Q p 0 (L - (p + 0 + 1))) (QBinom.sumN K (fun c => SP K Q p (c + 1) (L - (p + (c + 1) + 1))) p) :=
    QBinom.sumN_shift K (posO K Q p L) p
  have e2 : QBinom.sumN K (negO K Q p L) (p + 1 + 1)
      = K.add (SN K Q p 0 (L - (p + 1 + 0))) (K.add (SN K Q p (0 + 1) (L - (p + 1 + (0 + 1))))
          (QBinom.sumN K (fun c => SN K Q p (c + 1 + 1) (L - (p + 1 + (c + 1 + 1)))) p)) :=
    (QBinom.sumN_shift K (negO K Q p L) (p + 1)).trans
      (congrArg (K.add (negO K Q p L 0)) (QBinom.sumN_shift K (fun k => negO K Q p L (k + 1)) p))
  unfold BoxO
  rw [e1, e2]
  unfold DC N0
  rw [QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul, sumN_negmul K]
  generalize SP K Q p 0 (L - (p + 0 + 1)) = a0
  generalize QBinom.sumN K (fun c => SP K Q p (c + 1) (L - (p + (c + 1) + 1))) p = aS
  generalize SN K Q p 0 (L - (p + 1 + 0)) = n0
  generalize SN K Q p (0 + 1) (L - (p + 1 + (0 + 1))) = n1
  generalize QBinom.sumN K (fun c => SN K Q p (c + 1 + 1) (L - (p + 1 + (c + 1 + 1)))) p = nS
  generalize cN K (2 * p + 3) = A; generalize pwR K Q (4 * p + 5) = w; generalize cN K (2 * p + 2) = B
  lib_ring

theorem box_ge_band (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p T : Nat) (hT : 5 ≤ T) :
    O.le (BandO K Q p T) (BoxO K Q p (2 * p + 2 + T)) := by
  rw [boxO_eq K Q p]
  have ea : 2 * p + 2 + T - (p + 0 + 1) = T + p + 1 := by
    rw [show 2 * p + 2 + T = (p + 0 + 1) + (T + p + 1) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have eb : 2 * p + 2 + T - (p + 1 + (0 + 1)) = T + p := by
    rw [show 2 * p + 2 + T = (p + 1 + (0 + 1)) + (T + p) by lib_nat]; exact LibNatSub.add_sub_l _ _
  rw [ea, eb]
  unfold BandO
  have h0 : O.le (E0 K Q p T T T) (E0 K Q p (T + p + 1) (T + p) (T + p + 1)) :=
    O.le_trans _ _ _ (e0_same K O h1 h10 Q hQ0 hQ1 h19 p T hT (p + 1)) (e0_drop K O h1 Q hQ0 p (T + p + 1) (T + p) (T + p + 1))
  refine O.add_le_add _ _ _ _ h0 (DiagBandE.sum_le K O _ _ p ?_)
  intro c hc
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  have e1 : 2 * p + 2 + T - (p + (c + 1) + 1) = T + r + 1 := by
    rw [show 2 * p + 2 + T = (p + (c + 1) + 1) + (T + r + 1) by rw [← hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have e2 : 2 * p + 2 + T - (p + 1 + (c + 1 + 1)) = T + r := by
    rw [show 2 * p + 2 + T = (p + 1 + (c + 1 + 1)) + (T + r) by rw [← hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  show O.le (DC K Q p (c + 1) T T) (DC K Q p (c + 1) (2 * p + 2 + T - (p + (c + 1) + 1))
    (2 * p + 2 + T - (p + 1 + (c + 1 + 1))))
  rw [e1, e2]
  exact O.le_trans _ _ _ (dc_same K O h1 h10 Q hQ0 hQ1 h19 p (c + 1) T hc (r + 1))
    (dc_drop K O h1 Q hQ0 p (c + 1) (T + r + 1) (T + r) hc)

theorem boxO_eventual (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p : Nat)
    (hH : O.le K.zero (BandO K Q p 5)) : ∀ d, O.le K.zero (BoxO K Q p (2 * p + 7 + d)) := by
  intro d
  have b := box_ge_band K O h1 h10 Q hQ0 hQ1 h19 p (5 + d) (by lib_nat_le)
  rw [show 2 * p + 2 + (5 + d) = 2 * p + 7 + d by lib_nat] at b
  exact O.le_trans _ _ _ hH (O.le_trans _ _ _ (band_up K O h1 h10 Q hQ0 hQ1 h19 p d) b)

/-- **odd n = 2p + 1: the heat-lr inequality at every length L, given the finite head BandO p 5 ≥ 0** -/
theorem lr_odd_head (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p : Nat)
    (hH : O.le K.zero (BandO K Q p 5)) (L : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) :=
  DiagLR.lr_odd K O h1 h10 Q hQ0 hQne hQ1 h19 p (2 * p + 7) (boxO_eventual K O h1 h10 Q hQ0 hQ1 h19 p hH) L

end DiagBandO

#print axioms DiagBandO.sp_succ
#print axioms DiagBandO.sn_succ
#print axioms DiagBandO.pairO_nn
#print axioms DiagBandO.tri_nn
#print axioms DiagBandO.dc_step
#print axioms DiagBandO.dc_drop
#print axioms DiagBandO.e0_step
#print axioms DiagBandO.e0_drop
#print axioms DiagBandO.dc_same
#print axioms DiagBandO.e0_same
#print axioms DiagBandO.band_mono
#print axioms DiagBandO.band_up
#print axioms DiagBandO.boxO_eq
#print axioms DiagBandO.box_ge_band
#print axioms DiagBandO.boxO_eventual
#print axioms DiagBandO.lr_odd_head
