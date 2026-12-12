/-
  ym/HeatN0Box — T45, G78m 6f-A′-1 at every truncation length (n = 0): for 0 ≤ Q ≤ 1 with 1 ≤ N(1 − Q) for
  some N, and every L,
      1·4q²C_1(L) ≤ 2 Q³·4q²C_0(L).
  For n = 0 there is one diagonal; at L = k + 1 the difference is
      T k = 2Q·Σ_{m<k} pairT Q m + pos k,     pos m = 2Q³(2m+2)² Q^{(2m+2)²},  neg m = 2(2m+2)(2m+4) Q^{(2m+3)²+1},
  with pos m − neg m = 2Q·pairT Q m (N0Small). The steps δ k = T(k+1) − T k = pos(k+1) − neg k change sign at
  most once (δ k ≤ 0 ⇒ δ(k+1) ≤ 0, since (2k+2)(2k+6) ≤ (2k+4)² and Q⁴ ≤ 1), T 0 ≥ 0, and T k ≥ 0 for large k
  by N0Cover.n0_eventually; hence T k ≥ 0 for every k.
    posT, negT, pair_eq      the terms and pos − neg = 2Q·pairT
    TT, dT, tt_succ          T k and the step identity
    pw0, nw0, box_eq         the box-truncated difference equals T k
    sc                       one sign change
    dn_all, tt_le, tt_nn     the rise-then-fall argument
    lr_n0                    the inequality above
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairG
import ym.N0Cover

namespace HeatN0Box

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def posT (Q : R) (m : Nat) : R :=
  K.mul (cN K 2) (K.mul (pwR K Q 3) (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2)))))

def negT (Q : R) (m : Nat) : R :=
  K.mul (cN K 2) (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K Q ((2 * m + 3) * (2 * m + 3) + 1)))

theorem pair_eq (Q : R) (m : Nat) :
    K.add (posT K Q m) (K.neg (negT K Q m)) = K.mul (K.mul (cN K 2) Q) (N0Small.pairT K Q m) := by
  unfold posT negT N0Small.pairT
  rw [GKS.pwR_add K Q ((2 * m + 2) * (2 * m + 2)) 2, GKS.pwR_add K Q ((2 * m + 3) * (2 * m + 3)) 1,
    show pwR K Q 3 = K.mul (K.mul (K.mul K.one Q) Q) Q from rfl, show pwR K Q 2 = K.mul (K.mul K.one Q) Q from rfl,
    show pwR K Q 1 = K.mul K.one Q from rfl]
  generalize pwR K Q ((2 * m + 2) * (2 * m + 2)) = A; generalize pwR K Q ((2 * m + 3) * (2 * m + 3)) = B
  generalize cN K ((2 * m + 2) * (2 * m + 2)) = a; generalize cN K ((2 * m + 2) * (2 * m + 4)) = b
  generalize cN K 2 = c
  lib_ring

def TT (Q : R) (k : Nat) : R := K.add (K.mul (K.mul (cN K 2) Q) (N0Split.sumT K Q k)) (posT K Q k)

def dT (Q : R) (k : Nat) : R := K.add (posT K Q (k + 1)) (K.neg (negT K Q k))

theorem tt_succ (Q : R) (k : Nat) : TT K Q (k + 1) = K.add (TT K Q k) (dT K Q k) := by
  unfold TT dT
  rw [show N0Split.sumT K Q (k + 1) = K.add (N0Split.sumT K Q k) (N0Small.pairT K Q k) from rfl]
  have e := pair_eq K Q k
  generalize N0Small.pairT K Q k = P at e ⊢
  generalize N0Split.sumT K Q k = s
  generalize posT K Q (k + 1) = b
  generalize posT K Q k = a at e ⊢
  generalize negT K Q k = c at e ⊢
  generalize K.mul (cN K 2) Q = m at e ⊢
  rw [show K.add (K.mul m (K.add s P)) b = K.add (K.add (K.mul m s) b) (K.mul m P) by lib_ring, ← e]
  lib_ring

theorem pw0 (Q : R) (t : Nat) :
    K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3)) (mulS K (2 * 0) (wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0))))
      = posT K Q t := by
  show K.mul (cN K 2) (K.mul (pwR K Q 3) (wgt K Q (2 * 0 + 2 + 2 * t) 0)) = posT K Q t
  rw [PairNW.wgt_eq K Q (2 * 0 + 2 + 2 * t) 0 ((2 * t + 2) * (2 * t + 2)) (by lib_nat),
    show (2 * 0 + 2 + 2 * t) * (2 * 0 + 2 + 2 * t) + 0 * 0 = (2 * t + 2) * (2 * t + 2) by lib_nat]
  unfold posT
  generalize pwR K Q 3 = a; generalize cN K ((2 * t + 2) * (2 * t + 2)) = b
  generalize pwR K Q ((2 * t + 2) * (2 * t + 2)) = c; generalize cN K 2 = d
  lib_ring

theorem nw0 (Q : R) (t : Nat) :
    K.mul (cN K (2 * 0 + 1)) (mulS K (2 * 0 + 1) (wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1))) = negT K Q t := by
  show K.mul (cN K 1) (K.add (wgt K Q (2 * 0 + 3 + 2 * t) 1) (wgt K Q (2 * 0 + 3 + 2 * t) 1)) = negT K Q t
  rw [PairNW.wgt_eq K Q (2 * 0 + 3 + 2 * t) 1 ((2 * t + 2) * (2 * t + 4)) (by lib_nat),
    show (2 * 0 + 3 + 2 * t) * (2 * 0 + 3 + 2 * t) + 1 * 1 = (2 * t + 3) * (2 * t + 3) + 1 by lib_nat]
  unfold negT
  rw [show cN K 1 = K.add K.one K.zero from rfl, show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
  generalize cN K ((2 * t + 2) * (2 * t + 4)) = b; generalize pwR K Q ((2 * t + 3) * (2 * t + 3) + 1) = c
  lib_ring

/-- the box-truncated difference at L = k + 1 -/
theorem box_eq (Q : R) : ∀ k,
    K.add (K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3))
        (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (k + 1)))))
      (K.neg (K.mul (cN K (2 * 0 + 1))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) k))))
      = TT K Q k
  | 0 => by
    show K.add (K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3))
        (mulS K (2 * 0) (K.add K.zero (wgt K Q (2 * 0 + 2 + 2 * 0) (2 * 0))))))
      (K.neg (K.mul (cN K (2 * 0 + 1)) (mulS K (2 * 0 + 1) K.zero))) = TT K Q 0
    rw [mulS_add K, HeatAsm.mulS_zero K, HeatAsm.mulS_zero K]
    unfold TT
    rw [show N0Split.sumT K Q 0 = K.zero from rfl, ← pw0 K Q 0]
    generalize mulS K (2 * 0) (wgt K Q (2 * 0 + 2 + 2 * 0) (2 * 0)) = w
    generalize cN K (2 * 0 + 2) = a; generalize pwR K Q (4 * 0 + 3) = u; generalize cN K (2 * 0 + 1) = b
    generalize cN K 2 = c
    lib_ring
  | k + 1 => by
    rw [show QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (k + 1 + 1)
        = K.add (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (k + 1))
          (wgt K Q (2 * 0 + 2 + 2 * (k + 1)) (2 * 0)) from rfl,
      show QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) (k + 1)
        = K.add (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) k)
          (wgt K Q (2 * 0 + 3 + 2 * k) (2 * 0 + 1)) from rfl,
      mulS_add K, mulS_add K, tt_succ K Q k, ← box_eq Q k]
    unfold dT
    rw [← pw0 K Q (k + 1), ← nw0 K Q k]
    generalize mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (k + 1)) = S1
    generalize mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) k) = S2
    generalize mulS K (2 * 0) (wgt K Q (2 * 0 + 2 + 2 * (k + 1)) (2 * 0)) = w1
    generalize mulS K (2 * 0 + 1) (wgt K Q (2 * 0 + 3 + 2 * k) (2 * 0 + 1)) = w2
    generalize cN K (2 * 0 + 2) = a; generalize pwR K Q (4 * 0 + 3) = u; generalize cN K (2 * 0 + 1) = b
    lib_ring

/-- one sign change, core: pos(k+1) ≤ neg k ⇒ pos(k+2) ≤ neg(k+1) -/
theorem sc_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k : Nat) (hh : O.le (posT K Q (k + 1)) (negT K Q k)) : O.le (posT K Q (k + 1 + 1)) (negT K Q (k + 1)) := by
  unfold posT negT at hh ⊢
  rw [show (2 * (k + 1) + 2) * (2 * (k + 1) + 2) = (2 * k + 4) * (2 * k + 4) by lib_nat] at hh
  rw [show (2 * (k + 1 + 1) + 2) * (2 * (k + 1 + 1) + 2) = (2 * k + 6) * (2 * k + 6) by lib_nat,
    show (2 * (k + 1) + 2) * (2 * (k + 1) + 4) = (2 * k + 4) * (2 * k + 6) by lib_nat,
    show (2 * (k + 1) + 3) * (2 * (k + 1) + 3) + 1 = (2 * k + 3) * (2 * k + 3) + 1 + (8 * k + 16) by lib_nat,
    GKS.pwR_add K Q ((2 * k + 3) * (2 * k + 3) + 1) (8 * k + 16)]
  have e1 : K.mul (pwR K Q 3) (pwR K Q ((2 * k + 4) * (2 * k + 4)))
      = K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9)) := by
    rw [← GKS.pwR_add K Q 3, show 3 + (2 * k + 4) * (2 * k + 4) = (2 * k + 3) * (2 * k + 3) + 1 + (4 * k + 9) by lib_nat,
      GKS.pwR_add K Q ((2 * k + 3) * (2 * k + 3) + 1)]
  have e2 : K.mul (pwR K Q 3) (pwR K Q ((2 * k + 6) * (2 * k + 6)))
      = K.mul (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (8 * k + 16)))
          (K.mul (pwR K Q (4 * k + 9)) (pwR K Q 4)) := by
    rw [← GKS.pwR_add K Q 3,
      show 3 + (2 * k + 6) * (2 * k + 6) = (2 * k + 3) * (2 * k + 3) + 1 + (8 * k + 16) + (4 * k + 9 + 4) by lib_nat,
      GKS.pwR_add K Q ((2 * k + 3) * (2 * k + 3) + 1 + (8 * k + 16)), GKS.pwR_add K Q ((2 * k + 3) * (2 * k + 3) + 1),
      GKS.pwR_add K Q (4 * k + 9) 4]
  have hPE := ThetaDup5.pw_nn K O Q hQ0 h1 ((2 * k + 3) * (2 * k + 3) + 1)
  have hr := ThetaDup5.pw_nn K O Q hQ0 h1 (4 * k + 9)
  have hZ := ThetaDup5.pw_nn K O Q hQ0 h1 (8 * k + 16)
  have q4 := HeatClass.pw_le_one K O Q hQ0 hQ1 4
  have c2 := N0CellD.one_le_cN K O h1 2 (by decide)
  have cA1 := N0CellD.one_le_cN K O h1 ((2 * k + 4) * (2 * k + 4)) (by lib_nat_le)
  have cA2 := SU2CharExp.cN_nn K O h1 ((2 * k + 6) * (2 * k + 6))
  -- cancel the factor 2 in hh
  have hh' : O.le (K.mul (cN K ((2 * k + 4) * (2 * k + 4))) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9))))
      (K.mul (cN K ((2 * k + 2) * (2 * k + 4))) (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1))) := by
    apply O.pos_cancel _ _ (cN K 2) (O.le_trans _ _ _ h1 c2) (N0CellD.ne_of_one_le K O h1 h10 _ c2)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_))
    · rw [← e1]
      generalize pwR K Q 3 = a; generalize pwR K Q ((2 * k + 4) * (2 * k + 4)) = b
      generalize cN K ((2 * k + 4) * (2 * k + 4)) = c; generalize cN K 2 = d; lib_ring
    · generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = a; generalize cN K ((2 * k + 2) * (2 * k + 4)) = c
      generalize cN K 2 = d; lib_ring
  -- cA2·Y ≤ cB1·PE with Y = PE·r
  have core : (2 * k + 6) * (2 * k + 2) ≤ (2 * k + 4) * (2 * k + 4) := by lib_nat_le
  have nat : (2 * k + 6) * (2 * k + 6) * ((2 * k + 2) * (2 * k + 4)) ≤ (2 * k + 4) * (2 * k + 6) * ((2 * k + 4) * (2 * k + 4)) := by
    have s := Nat.mul_le_mul_left ((2 * k + 6) * (2 * k + 4)) core
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s (Nat.le_of_eq (by lib_nat)))
  have hN := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K ((2 * k + 6) * (2 * k + 6)), SU2CharExp.cN_mul K ((2 * k + 4) * (2 * k + 6))] at hN
  have W : O.le (K.mul (cN K ((2 * k + 6) * (2 * k + 6))) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9))))
      (K.mul (cN K ((2 * k + 4) * (2 * k + 6))) (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1))) := by
    apply O.pos_cancel _ _ (cN K ((2 * k + 4) * (2 * k + 4))) (O.le_trans _ _ _ h1 cA1) (N0CellD.ne_of_one_le K O h1 h10 _ cA1)
    have s1 := N0CellC.mul_le_l K O _ _ _ cA2 hh'
    have s2 := O.mul_le_mul_right _ _ _ hN hPE
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K ((2 * k + 6) * (2 * k + 6)) = a; generalize cN K ((2 * k + 4) * (2 * k + 4)) = b
      generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = p; generalize pwR K Q (4 * k + 9) = r; lib_ring
    · generalize cN K ((2 * k + 6) * (2 * k + 6)) = a; generalize cN K ((2 * k + 2) * (2 * k + 4)) = b
      generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = p; lib_ring
    · generalize cN K ((2 * k + 4) * (2 * k + 6)) = a; generalize cN K ((2 * k + 4) * (2 * k + 4)) = b
      generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = p; lib_ring
  have Y0 := O.mul_nonneg _ _ hPE hr
  have W4 : O.le (K.mul (cN K ((2 * k + 6) * (2 * k + 6)))
      (K.mul (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9))) (pwR K Q 4)))
      (K.mul (cN K ((2 * k + 6) * (2 * k + 6))) (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9)))) := by
    apply N0CellC.mul_le_l K O _ _ _ cA2
    have := N0CellC.mul_le_l K O _ _ _ Y0 q4
    rw [show K.mul (K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9))) K.one
      = K.mul (pwR K Q ((2 * k + 3) * (2 * k + 3) + 1)) (pwR K Q (4 * k + 9)) by lib_ring] at this
    exact this
  have F := N0CellC.mul_le_l K O _ _ _ (O.mul_nonneg _ _ (O.le_trans _ _ _ h1 c2) hZ) (O.le_trans _ _ _ W4 W)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ F (N0Close.le_eq K O _ _ ?_))
  · rw [show K.mul (pwR K Q 3) (K.mul (cN K ((2 * k + 6) * (2 * k + 6))) (pwR K Q ((2 * k + 6) * (2 * k + 6))))
        = K.mul (cN K ((2 * k + 6) * (2 * k + 6))) (K.mul (pwR K Q 3) (pwR K Q ((2 * k + 6) * (2 * k + 6)))) by lib_ring, e2]
    generalize cN K ((2 * k + 6) * (2 * k + 6)) = a; generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = p
    generalize pwR K Q (8 * k + 16) = z; generalize pwR K Q (4 * k + 9) = r; generalize pwR K Q 4 = w
    generalize cN K 2 = c; lib_ring
  · generalize cN K ((2 * k + 4) * (2 * k + 6)) = a; generalize pwR K Q ((2 * k + 3) * (2 * k + 3) + 1) = p
    generalize pwR K Q (8 * k + 16) = z; generalize cN K 2 = c; lib_ring

theorem sc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k : Nat) (h : O.le (dT K Q k) K.zero) : O.le (dT K Q (k + 1)) K.zero := by
  unfold dT at h ⊢
  have hh : O.le (posT K Q (k + 1)) (negT K Q k) := by
    apply ThetaLow.le_of_sub K O
    have := O.add_le_add _ _ _ _ h (O.le_refl (K.add (negT K Q k) (K.neg (posT K Q (k + 1)))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_))
    · generalize posT K Q (k + 1) = a; generalize negT K Q k = b; lib_ring
    · generalize posT K Q (k + 1) = a; generalize negT K Q k = b; lib_ring
  have g := O.add_le_add _ _ _ _ (sc_core K O h1 h10 Q hQ0 hQ1 k hh) (O.le_refl (K.neg (negT K Q (k + 1))))
  refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
  generalize negT K Q (k + 1) = b; lib_ring

theorem dn_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k : Nat) (h : O.le (dT K Q k) K.zero) : ∀ m, O.le (dT K Q (k + m)) K.zero
  | 0 => h
  | m + 1 => sc K O h1 h10 Q hQ0 hQ1 (k + m) (dn_all h1 h10 Q hQ0 hQ1 k h m)

theorem tt_le (Q : R) (k : Nat) (h : ∀ m, O.le (dT K Q (k + m)) K.zero) : ∀ d, O.le (TT K Q (k + d)) (TT K Q k)
  | 0 => O.le_refl _
  | d + 1 => by
    rw [show k + (d + 1) = k + d + 1 from rfl, tt_succ K Q (k + d)]
    have := O.add_le_add _ _ _ _ (tt_le Q k h d) (h d)
    refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
    generalize TT K Q k = a; lib_ring

theorem posT_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (m : Nat) : O.le K.zero (posT K Q m) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 3)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O Q hQ0 h1 _)))

/-- T k ≥ 0 for every k -/
theorem tt_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (N : Nat) (hN : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q)))) : ∀ k, O.le K.zero (TT K Q k) := by
  obtain ⟨J, hJ⟩ := N0Cover.n0_eventually K O h1 h10 Q hQ0 hQ1 N hN
  have c2Q : O.le K.zero (K.mul (cN K 2) Q) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) hQ0
  have late : ∀ d, O.le K.zero (TT K Q (J + d)) := fun d => by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ c2Q (hJ d)) (posT_nn K O h1 Q hQ0 (J + d))
    rw [K.zero_add] at this
    exact this
  intro k
  induction k with
  | zero =>
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ c2Q (O.le_refl K.zero)) (posT_nn K O h1 Q hQ0 0)
    rw [K.zero_add] at this
    exact this
  | succ k ih =>
    cases O.le_total K.zero (dT K Q k) with
    | inl hd =>
      rw [tt_succ K Q k]
      have := O.add_le_add _ _ _ _ ih hd
      rw [K.zero_add] at this
      exact this
    | inr hd =>
      have hall := dn_all K O h1 h10 Q hQ0 hQ1 k hd
      have h' : ∀ m, O.le (dT K Q (k + 1 + m)) K.zero := fun m => by
        rw [show k + 1 + m = k + (m + 1) by lib_nat]
        exact hall (m + 1)
      have hle := tt_le K O Q (k + 1) h' J
      rw [show k + 1 + J = J + (k + 1) by lib_nat] at hle
      exact O.le_trans _ _ _ (late (k + 1)) hle

/-- **n = 0, every length L** -/
theorem lr_n0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (N : Nat) (hN : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q)))) (L : Nat) :
    O.le (K.mul (cN K (2 * 0 + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * 0 + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * 0)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q 0 L, HeatAsmG.cgc_oddG K Q 0 L]
  apply ThetaLow.le_of_sub K O
  rw [← lin3 K (cN K (2 * 0 + 2)) (pwR K Q (4 * 0 + 3)) (cN K (2 * 0 + 1))]
  cases L with
  | zero =>
    show O.le K.zero (K.add K.zero (K.add (K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3)) (mulS K (2 * 0) K.zero)))
      (K.neg (K.mul (cN K (2 * 0 + 1)) (mulS K (2 * 0 + 1) K.zero)))))
    rw [HeatAsm.mulS_zero K, HeatAsm.mulS_zero K]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ k =>
    show O.le K.zero (K.add K.zero (K.add (K.mul (cN K (2 * 0 + 2)) (K.mul (pwR K Q (4 * 0 + 3))
        (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 2 + 2 * t) (2 * 0)) (k + 1)))))
      (K.neg (K.mul (cN K (2 * 0 + 1))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * 0 + 3 + 2 * t) (2 * 0 + 1)) k))))))
    rw [box_eq K Q k, K.zero_add]
    exact tt_nn K O h1 h10 Q hQ0 hQ1 N hN k

end HeatN0Box

#print axioms HeatN0Box.pair_eq
#print axioms HeatN0Box.tt_succ
#print axioms HeatN0Box.pw0
#print axioms HeatN0Box.nw0
#print axioms HeatN0Box.box_eq
#print axioms HeatN0Box.sc_core
#print axioms HeatN0Box.sc
#print axioms HeatN0Box.dn_all
#print axioms HeatN0Box.tt_le
#print axioms HeatN0Box.posT_nn
#print axioms HeatN0Box.tt_nn
#print axioms HeatN0Box.lr_n0
