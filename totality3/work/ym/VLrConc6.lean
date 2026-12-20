/-
  ym/VLrConc6 — T45, G78m 6f-A′-2c: the concavity of J(n)/((n+1)(n+4)²) along n, n + 2, n + 4 (heat-lr at L = ∞) without the
  bound 4n·w ≤ 5 of VLrConc.conc: the order-6 certificates of VLrConcC6 (variable N = n − 1) with the binomial bounds of VBin6 and VBin30.
    val_mk6   the certificate combination as the bookkeeping sum VLrConc.XX
    xx_cong   XX depends on its index functions only through their values
    conc6     **0 ≤ DD(n)** for n = m + 1 when 5n·y ≤ 29 + 5y, y = 2w + w² (moments G(n + j), 2 ≤ j ≤ 9, near V − (n + j)²·S)
  Lean 4 core only, no axioms.
-/
import ym.VLrConc
import ym.VLrConcC6
import ym.VBin30

namespace VLrConc6

open YMChain LinkIntegral SU2Char VSosP VLrConc VLrRec
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ep6 (ρ : Nat → R) (p : VSosQ.P) : R := eval K ρ (VSosQ.toE p)

theorem xx_cong (W0 W2 W4 k0 k2 k4 k6 q s c t q8 q4 q2 : R) (n n' g g' : Nat → R) (hn : ∀ k, n k = n' k) (hg : ∀ k, g k = g' k) :
    XX K W0 W2 W4 k0 k2 k4 k6 q n g s c t q8 q4 q2 = XX K W0 W2 W4 k0 k2 k4 k6 q n' g' s c t q8 q4 q2 := by
  unfold XX
  rw [hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7, hn 8, hn 9, hn 10, hg 2, hg 3, hg 4, hg 5, hg 6, hg 7, hg 8, hg 9]

theorem val_mk6 (ρ : Nat → R) (g : Nat → R) (Sp : VSosQ.P) : VSosQ.valG K ρ g (VLrConcC6.mkL Sp)
    = XX K (ep6 K ρ VLrConcC6.w0) (ep6 K ρ VLrConcC6.w2) (ep6 K ρ VLrConcC6.w4) (ep6 K ρ (VLrConcC6.KQ 2 3)) (ep6 K ρ (VLrConcC6.KQ 4 5)) (ep6 K ρ (VLrConcC6.KQ 6 7))
        (ep6 K ρ (VLrConcC6.KQ 8 9)) (ep6 K ρ VLrConcC6.qp) (fun k => NN K ρ (k + 1)) (fun j => g (j + 1)) (ep6 K ρ Sp) (LibRing.castN K 720)
        (LibRing.castN K 2) (LibRing.pw K (ep6 K ρ VLrConcC6.qp) 8) (LibRing.pw K (ep6 K ρ VLrConcC6.qp) 4) (LibRing.pw K (ep6 K ρ VLrConcC6.qp) 2) := rfl

set_option maxRecDepth 100000 in
theorem cSA : RingD.check (VSosQ.toE VLrConcC6.SA) (VBin6.SAy (.add (.var 0) .one) (VSosQ.toE VLrConcC6.yp)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cSB : RingD.check (VSosQ.toE VLrConcC6.SB) (VBin30.SXy (.add (.var 0) .one) (VSosQ.toE VLrConcC6.yp)) = true := by
  decide +kernel

theorem hN (w : R) (m k : Nat) : NN K (rh K w m) (k + 1) = NN K (rh K w (m + 1)) k := by
  show K.add (cN K m) (LibRing.castN K (k + 1)) = K.add (cN K (m + 1)) (LibRing.castN K k)
  rw [castN_eq, castN_eq, ← SU2Char.cN_add, ← SU2Char.cN_add, show m + (k + 1) = m + 1 + k by lib_nat]

theorem wte (w : R) (m a b : Nat) : ep6 K (rh K w m) (VLrConcC6.Wt a b) = ep K (rh K w (m + 1)) (VLrConcC.Wt a b) := by
  show K.mul (NN K (rh K w m) (a + 1)) (NN K (rh K w m) (b + 1)) = K.mul (NN K (rh K w (m + 1)) a) (NN K (rh K w (m + 1)) b)
  rw [hN, hN]

theorem kqe (w : R) (m a b : Nat) : ep6 K (rh K w m) (VLrConcC6.KQ a b) = ep K (rh K w (m + 1)) (VLrConcC.KQ a b) := by
  show K.add (K.mul (K.mul (NN K (rh K w m) (a + 1)) (NN K (rh K w m) (b + 1))) (K.add (K.mul (LibRing.castN K 2) w) (K.mul w w))) (LibRing.castN K 2)
    = K.add (K.mul (K.mul (NN K (rh K w (m + 1)) a) (NN K (rh K w (m + 1)) b)) (K.add (K.mul (LibRing.castN K 2) w) (K.mul w w))) (LibRing.castN K 2)
  rw [hN, hN]

theorem w0e (w : R) (m : Nat) : ep6 K (rh K w m) VLrConcC6.w0 = ep K (rh K w (m + 1)) VLrConcC.w0 := by
  show K.mul (ep6 K (rh K w m) (VLrConcC6.Wt 3 6)) (ep6 K (rh K w m) (VLrConcC6.Wt 5 8)) = K.mul (ep K (rh K w (m + 1)) (VLrConcC.Wt 3 6)) (ep K (rh K w (m + 1)) (VLrConcC.Wt 5 8))
  rw [wte, wte]

theorem w2e (w : R) (m : Nat) : ep6 K (rh K w m) VLrConcC6.w2 = ep K (rh K w (m + 1)) VLrConcC.w2 := by
  show K.mul (ep6 K (rh K w m) (VLrConcC6.Wt 1 4)) (ep6 K (rh K w m) (VLrConcC6.Wt 5 8)) = K.mul (ep K (rh K w (m + 1)) (VLrConcC.Wt 1 4)) (ep K (rh K w (m + 1)) (VLrConcC.Wt 5 8))
  rw [wte, wte]

theorem w4e (w : R) (m : Nat) : ep6 K (rh K w m) VLrConcC6.w4 = ep K (rh K w (m + 1)) VLrConcC.w4 := by
  show K.mul (ep6 K (rh K w m) (VLrConcC6.Wt 1 4)) (ep6 K (rh K w m) (VLrConcC6.Wt 3 6)) = K.mul (ep K (rh K w (m + 1)) (VLrConcC.Wt 1 4)) (ep K (rh K w (m + 1)) (VLrConcC.Wt 3 6))
  rw [wte, wte]

variable (h1 : O.le K.zero K.one)

include h1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **the second difference is nonnegative** (order-6 range: 5n·y ≤ 29 + 5y) -/
theorem conc6 (h10 : K.one ≠ K.zero) (Q w : R) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one) (hw : YMChain.Pos K O w)
    (hw9 : O.le (K.mul (cN K 9) w) K.one) (m : Nat)
    (h3 : O.le (K.mul (K.mul (cN K 5) (cN K (m + 1))) (K.add (K.mul (cN K 2) w) (K.mul w w)))
      (K.add (cN K 29) (K.mul (cN K 5) (K.add (K.mul (cN K 2) w) (K.mul w w)))))
    (G : Nat → R) (V S η : R) (hS : O.le K.zero S) (hV0 : O.le S (K.mul w V))
    (hV1 : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) S))
    (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) S))
    (hG : ∀ j, 2 ≤ j → j ≤ 9 → Near K O (rh K w (m + 1)) (fun j => G (m + 1 + j)) V S η j) : O.le K.zero (DD K Q G w (m + 1)) := by
  have dom : VSosQ.Dom K O (rh K w m) := ⟨h1, B2Box.cN_nn K O h1 m, hw.1, hw9⟩
  have qp0 : YMChain.Pos K O (K.add K.one w) := ⟨HeatGoodL.add_nn K O _ _ h1 hw.1, by rw [K.add_comm]; exact DiagRho.add_ne K O w K.one hw.1 h1 h10⟩
  have hd : YMChain.Pos K O (eval K (rh K w m) (VLrConcC6.dE)) := by
    have c60 : YMChain.Pos K O (LibRing.castN K 60) := by rw [castN_eq]; exact B2Box.pos_succ K O h1 h10 59
    have q' : YMChain.Pos K O (K.add (LibRing.castN K 1) w) := by
      rw [castN_eq, show K.add (cN K 1) w = K.add K.one w by show K.add (K.add K.one K.zero) w = _; lib_ring]
      exact qp0
    exact B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ c60 hw) q'
  have Vl : O.le (K.mul (eval K (rh K w m) (VLrConcC6.vE 60)) S) (K.mul (eval K (rh K w m) VLrConcC6.dE) V) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 60) qp0.1) (VHPart.le_sub K O _ _ hV0)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 5) (O.mul_nonneg _ _ hw.1 hw.1)) hS
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) V)
      (K.neg (K.mul (K.add (K.add (K.mul (LibRing.castN K 60) (LibRing.pw K (K.add (LibRing.castN K 1) w) 2))
        (K.neg (K.mul (LibRing.castN K 60) (K.mul w (K.add (LibRing.castN K 1) w))))) (K.neg (K.mul (LibRing.castN K 5) (LibRing.pw K w 2)))) S))
    rw [castN_eq, castN_eq, castN_eq]
    show _ = K.add (K.mul (K.mul (K.mul (cN K 60) w) (K.add (K.add K.one K.zero) w)) V)
      (K.neg (K.mul (K.add (K.add (K.mul (cN K 60) (K.mul (K.mul K.one (K.add (K.add K.one K.zero) w)) (K.add (K.add K.one K.zero) w)))
        (K.neg (K.mul (cN K 60) (K.mul w (K.add (K.add K.one K.zero) w))))) (K.neg (K.mul (cN K 5) (K.mul (K.mul K.one w) w)))) S))
    generalize cN K 60 = c60
    generalize cN K 5 = c5
    ring_z
  have Vh : O.le (K.mul (eval K (rh K w m) VLrConcC6.dE) V) (K.mul (eval K (rh K w m) (VLrConcC6.vE 24)) S) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 30) qp0.1) (VHPart.le_sub K O _ _ hV1)
    have b := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 6) hw.1) (O.mul_nonneg _ _ hw.1 hw.1)) hS
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.add (K.add (K.mul (LibRing.castN K 60) (LibRing.pw K (K.add (LibRing.castN K 1) w) 2))
        (K.neg (K.mul (LibRing.castN K 24) (K.mul w (K.add (LibRing.castN K 1) w))))) (K.neg (K.mul (LibRing.castN K 5) (LibRing.pw K w 2)))) S)
      (K.neg (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) V))
    rw [castN_eq, castN_eq, castN_eq, castN_eq]
    have e60 : cN K 60 = K.mul (cN K 2) (cN K 30) := SU2CharExp.cN_mul K 2 30
    have e30 : cN K 30 = K.add (cN K 24) (cN K 6) := SU2Char.cN_add K 24 6
    have e6 : cN K 6 = K.add (cN K 5) K.one := by rw [show cN K 6 = cN K (5 + 1) by rfl, SU2Char.cN_add]; show K.add (cN K 5) (K.add K.one K.zero) = _; lib_ring
    show _ = K.add (K.mul (K.add (K.add (K.mul (cN K 60) (K.mul (K.mul K.one (K.add (K.add K.one K.zero) w)) (K.add (K.add K.one K.zero) w)))
        (K.neg (K.mul (cN K 24) (K.mul w (K.add (K.add K.one K.zero) w))))) (K.neg (K.mul (cN K 5) (K.mul (K.mul K.one w) w)))) S)
      (K.neg (K.mul (K.mul (K.mul (cN K 60) w) (K.add (K.add K.one K.zero) w)) V))
    rw [e60, e30, e6]
    show K.add (K.mul (K.mul (K.add (cN K 24) (K.add (cN K 5) K.one)) (K.add K.one w)) (K.add (K.mul (K.add (K.add K.one (K.add K.one K.zero)) w) S) (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul w V))))) _
      = K.add (K.mul (K.add (K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) _) _) _) S) _
    show K.add (K.mul (K.mul (K.add (cN K 24) (K.add (cN K 5) K.one)) (K.add K.one w)) (K.add (K.mul (K.add (K.add K.one (K.add K.one K.zero)) w) S) (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul w V))))) _
      = K.add (K.mul (K.add (K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) _) _) _) S)
        (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) w) _) V))
    generalize cN K 24 = c24'
    generalize cN K 5 = c5
    ring_z
  have hη' : O.le (K.mul (eval K (rh K w m) VLrConcC6.dE) η) (K.mul (eval K (rh K w m) VLrConcC6.hE) S) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hw.1) qp0.1) (VHPart.le_sub K O _ _ hη)
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.mul (K.mul (LibRing.castN K 3) (LibRing.pw K w 3)) (K.add (LibRing.castN K 1) w)) S)
      (K.neg (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) η))
    rw [castN_eq, castN_eq, castN_eq, show cN K 60 = K.mul (cN K 3) (cN K 20) from SU2CharExp.cN_mul K 3 20]
    show _ = K.add (K.mul (K.mul (K.mul (cN K 3) (K.mul (K.mul (K.mul K.one w) w) w)) (K.add (K.add K.one K.zero) w)) S)
      (K.neg (K.mul (K.mul (K.mul (K.mul (cN K 3) (cN K 20)) w) (K.add (K.add K.one K.zero) w)) η))
    generalize cN K 3 = c3
    generalize cN K 20 = c20
    ring_z
  have nr : ∀ j, 2 ≤ j → j ≤ 9 → VSosQ.Near K O (rh K w m) (fun j => G (m + j)) V S η (j + 1) := by
    intro j a b
    have h := hG j a b
    have e1 : VSosQ.NJ K (rh K w m) (j + 1) = VSosP.NJ K (rh K w (m + 1)) j := by
      show K.add (cN K m) (cN K (j + 1)) = K.add (cN K (m + 1)) (cN K j)
      rw [← SU2Char.cN_add, ← SU2Char.cN_add, show m + (j + 1) = m + 1 + j by lib_nat]
    have e2 : G (m + (j + 1)) = G (m + 1 + j) := by rw [show m + (j + 1) = m + 1 + j by lib_nat]
    unfold VSosQ.Near
    rw [e1]
    show O.le _ (G (m + (j + 1))) ∧ O.le (G (m + (j + 1))) _
    rw [e2]
    exact h
  have nr' : ∀ j, 3 ≤ j → j ≤ 10 → VSosQ.Near K O (rh K w m) (fun j => G (m + j)) V S η j := by
    intro j
    cases j with
    | zero => intro a; exact absurd a (Nat.not_succ_le_zero _)
    | succ k => intro a b; exact nr k (Nat.le_of_succ_le_succ a) (Nat.le_of_succ_le_succ b)
  have near : ∀ Sp : VSosQ.P, ∀ t, t ∈ VLrConcC6.mkL Sp → VSosQ.Near K O (rh K w m) (fun j => G (m + j)) V S η t.2.2 := by
    intro Sp t ht
    have hj : 3 ≤ t.2.2 ∧ t.2.2 ≤ 10 := by
      unfold VLrConcC6.mkL at ht
      repeat (cases ht with
        | head => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
        | tail _ ht => ?_)
      cases ht
    exact nr' _ hj.1 hj.2
  have vA : O.le K.zero (VSosQ.valG K (rh K w m) (fun j => G (m + j)) VLrConcC6.LA) :=
    VSosQ.cert K O h10 _ dom _ V S η VLrConcC6.LA _ _ _ _ _ _ _ _ VLrConcC6.cA0 VLrConcC6.cA1 hd hS Vl Vh hη' (near VLrConcC6.SA)
  have vB : O.le K.zero (VSosQ.valG K (rh K w m) (fun j => G (m + j)) VLrConcC6.LB) :=
    VSosQ.cert K O h10 _ dom _ V S η VLrConcC6.LB _ _ _ _ _ _ _ _ VLrConcC6.cB0 VLrConcC6.cB1 hd hS Vl Vh hη' (near VLrConcC6.SB)
  have y0 : O.le K.zero (K.add (K.mul (cN K 2) w) (K.mul w w)) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) hw.1) (O.mul_nonneg _ _ hw.1 hw.1)
  have lo := VBin6.bin_lo6 K O h1 _ y0 (m + 1)
  have up := VBin30.bin_up30 K O h1 _ y0 (m + 1) h3
  have qq : K.add K.one (K.add (K.mul (cN K 2) w) (K.mul w w)) = K.mul (K.add K.one w) (K.add K.one w) := by
    show K.add K.one (K.add (K.mul (K.add K.one (K.add K.one K.zero)) w) (K.mul w w)) = _
    lib_ring
  have hc : cN K (m + 1) = K.add (cN K m) K.one := by
    show K.add K.one (cN K m) = _
    exact K.add_comm _ _
  have sA : ep6 K (rh K w m) VLrConcC6.SA = VBin6.ev2 K (K.add (cN K m) K.one) (K.add (K.mul (cN K 2) w) (K.mul w w)) (VBin6.SAy (.var 0) (.var 1)) :=
    RingD.sound K (rh K w m) _ _ cSA
  have sB : ep6 K (rh K w m) VLrConcC6.SB = VBin6.ev2 K (K.add (cN K m) K.one) (K.add (K.mul (cN K 2) w) (K.mul w w)) (VBin30.SXy (.var 0) (.var 1)) :=
    RingD.sound K (rh K w m) _ _ cSB
  rw [qq, hc, ← sA] at lo
  rw [qq, hc, ← sB] at up
  have q1 : ep6 K (rh K w m) VLrConcC6.qp = K.add K.one w := by
    show K.add (K.add K.one K.zero) w = _
    lib_ring
  have eA : VSosQ.valG K (rh K w m) (fun j => G (m + j)) VLrConcC6.LA = _ := val_mk6 K (rh K w m) (fun j => G (m + j)) VLrConcC6.SA
  have eB : VSosQ.valG K (rh K w m) (fun j => G (m + j)) VLrConcC6.LB = _ := val_mk6 K (rh K w m) (fun j => G (m + j)) VLrConcC6.SB
  rw [w0e, w2e, w4e, kqe, kqe, kqe, kqe, q1] at eA eB
  have hn : ∀ k, NN K (rh K w m) (k + 1) = NN K (rh K w (m + 1)) k := hN K w m
  have hg : ∀ k, G (m + (k + 1)) = G (m + 1 + k) := fun k => by rw [show m + (k + 1) = m + 1 + k by lib_nat]
  have eA2 := eA.trans (xx_cong K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hg)
  have eB2 := eB.trans (xx_cong K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hg)
  rw [xx_eq] at eA2 eB2
  rw [eA2] at vA
  rw [eB2] at vB
  have q8 := VSosP.pw_nn K O (K.add K.one w) h1 qp0.1 8
  have id := main_id K Q w hz G (m + 1)
  have pT : YMChain.Pos K O (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (m + 1 + 4)) := B2Box.pos_pw K O h1 h10 _ (B2Box.pos_mul K O _ _ qp0 qp0) _
  have p720 : YMChain.Pos K O (VBin6.c720 K) := by unfold VBin6.c720; rw [castN_eq]; exact B2Box.pos_succ K O h1 h10 719
  have pq4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ qp0 qp0) (B2Box.pos_mul K O _ _ qp0 qp0)
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ p720 (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ qp0 8) pq4) pT))
  have e : ∀ c x y : R, K.mul (K.mul c x) y = K.mul c (K.mul x y) := fun c x y => by lib_ring
  rw [e, id]
  unfold VBin6.c720 at lo up ⊢
  generalize DD K Q G w (m + 1) = dd
  generalize AA K _ _ _ _ _ _ _ _ _ _ = a at vA vB ⊢
  generalize CC K _ _ _ _ _ _ _ _ _ _ _ _ _ = c at vA vB ⊢
  generalize LibRing.pw K (K.add K.one w) 8 = Q8 at vA vB q8 ⊢
  generalize LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (m + 1 + 4) = T at lo up ⊢
  generalize LibRing.castN K 720 = f at vA vB lo up ⊢
  generalize ep6 K (rh K w m) VLrConcC6.SA = sa at vA lo
  generalize ep6 K (rh K w m) VLrConcC6.SB = sb at vB up
  cases O.le_total K.zero a with
  | inl ha =>
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ vA (O.mul_nonneg _ _ (O.mul_nonneg _ _ q8 (VHPart.le_sub K O _ _ lo)) ha)) (R2aAbs.leq K O _ _ ?_)
    lib_ring
  | inr ha =>
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ vB (O.mul_nonneg _ _ (O.mul_nonneg _ _ q8 (VHPart.le_sub K O _ _ up)) (VOneCut.nn_of_np K O _ ha))) (R2aAbs.leq K O _ _ ?_)
    lib_ring

end VLrConc6

#print axioms VLrConc6.xx_cong
#print axioms VLrConc6.val_mk6
#print axioms VLrConc6.cSA
#print axioms VLrConc6.cSB
#print axioms VLrConc6.hN
#print axioms VLrConc6.conc6
