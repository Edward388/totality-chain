/-
  ym/HeatLRMidO — T45, G78m 6f-A′-2d for odd n in the middle range: for n = 2p + 1, 0 ≤ Q, 5Q ≤ 4 and every L,
      (2p+2)·4q²C_{2p+2}(L) ≤ (2p+3) Q^{4p+5}·4q²C_{2p+1}(L).
  Same diagonal groups as HeatLRPairO/HeatLRPairG; only the group bounds change: the head group at t = 0 by
  PairNMid.domM15 (12B1 + 5B2 ≤ 15A, 3Q⁵ ≤ 1), at t ≥ 1 by PairN.domT15 (5Q^{4t+1} ≤ 2), the inner diagonal
  groups by PairN.domT with 5Q⁵ ≤ 2.
    hOm_nn, gOm_nn                     the groups for 5Q ≤ 4
    headO_core, termO_core, headR, rangeO   one diagonal at length N / L
    lr_odd_mid                         the inequality above
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairG
import ym.PairNMid

namespace HeatLRMidO

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone PairN PairNW
  HeatLRPair HeatLRPairO

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem hOm_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p t : Nat) : O.le K.zero (hO K Q p t) := by
  have f := PairNMid.mid_facts K O h1 h10 Q hQ0 h4
  have hh : O.le K.zero (headO K p t Q) := by
    cases t with
    | zero =>
      unfold headO
      exact PairNMid.domM15 K O h1 h10 Q hQ0 f.1 h4 f.2.1 _ _ _ _ _ (PairNMid.natOM p)
    | succ m' =>
      have hp : O.le (pwR K Q (4 * (m' + 1) + 1)) (pwR K Q 5) := by
        rw [show 4 * (m' + 1) + 1 = 5 + 4 * m' by lib_nat]
        exact SmallQ.pw_anti K O h1 Q hQ0 f.1 _ _
      have hy := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) hp) f.2.2
      unfold headO
      exact domT15 K O h1 h10 Q hQ0 f.1 _ _ _ _ _ (4 * (m' + 1) + 1) 0 4 (by lib_nat) (by lib_nat) hy (natOT p (m' + 1))
  rw [headO_id K Q p t] at hh
  unfold hO
  rw [show 2 * p + 3 + 2 * t = 2 * (p + t + 1) + 1 by lib_nat, show 2 * (p + 1) + 2 + 2 * t = 2 * (p + t + 1) + 2 by lib_nat]
  refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
  show _ = K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (K.add (wgt K Q (2 * (p + t + 1) + 1) 1) (wgt K Q (2 * (p + t + 1) + 1) 1))))
    (K.neg (K.mul (cN K (2 * p + 2)) (K.add (wgt K Q (2 * (p + t + 1) + 2) 0)
      (K.add (wgt K Q (2 * (p + t + 1) + 2) (2 * (0 + 1))) (wgt K Q (2 * (p + t + 1) + 2) (2 * (0 + 1)))))))
  rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
  generalize wgt K Q (2 * (p + t + 1) + 1) 1 = w1; generalize wgt K Q (2 * (p + t + 1) + 2) 0 = w0
  generalize wgt K Q (2 * (p + t + 1) + 2) (2 * (0 + 1)) = w2
  generalize cN K (2 * p + 3) = a; generalize cN K (2 * p + 2) = b; generalize pwR K Q (4 * p + 5) = u
  lib_ring

theorem gOm_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p c t : Nat) (hc : c + 1 ≤ p) : O.le K.zero (gO K Q p (c + 1) t) := by
  have f := PairNMid.mid_facts K O h1 h10 Q hQ0 h4
  obtain ⟨d, hd⟩ := LibNatSub.le_ex hc
  subst hd
  have hh : O.le K.zero (funO K t Q (c, d)) := by
    unfold funO
    exact domT K O h1 h10 Q hQ0 f.1 _ _ _ _ 5 (4 * t + 4 * (c + 1))
      (by show 4 * t + 4 * (c + 1) + 2 + 3 = 4 * t + 4 * (c + 1) + 5; lib_nat) f.2.2
      (natFO (c + 1 + d) (2 * (c + 1) + d + t + 1) (d + 1 + t))
  rw [funO_id K Q t c d] at hh
  unfold gO
  rw [show 2 * (c + 1 + d) + 3 + 2 * t = 2 * (c + 1 + d + t + 1) + 1 by lib_nat,
    show 2 * (c + 1 + d + 1) + 2 + 2 * t = 2 * (c + 1 + d + t + 1) + 2 by lib_nat]
  refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
  rw [mulS_two K (2 * (c + 1)) _,
    show mulS K (2 * (c + 1 + 1)) (wgt K Q (2 * (c + 1 + d + t + 1) + 2) (2 * (c + 1 + 1)))
      = K.mul (cN K 2) (wgt K Q (2 * (c + 1 + d + t + 1) + 2) (2 * (c + 1 + 1))) from mulS_two K (2 * (c + 1) + 1) _]

theorem headO_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p M : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (M + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (M + 1)))
          (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1))) M)))))) := by
  show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (mulS K (2 * 0 + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) M)
        (wgt K Q (2 * p + 3 + 2 * M) (2 * 0 + 1))))))
    (K.neg (K.mul (cN K (2 * p + 2))
      (K.add (mulS K (2 * 0) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) M)
          (wgt K Q (2 * (p + 1) + 2 + 2 * M) (2 * 0))))
        (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1))) M))))))
  rw [mulS_add K, mulS_add K, mulS_sum K, mulS_sum K, mulS_sum K]
  have hs := lin4 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (cN K (2 * p + 2))
    (fun t => mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)))
    (fun t => mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)))
    (fun t => mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))) M
  have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2)) (K.add (mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)))
        (mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))))))) M) :=
    sumN_nn_lt K O _ M (fun t _ => hOm_nn K O h1 h10 Q hQ0 h4 p t)
  rw [hs] at hg
  have hl := hOm_nn K O h1 h10 Q hQ0 h4 p M
  unfold hO at hl
  have hn2 : O.le K.zero (K.mul (cN K (2 * p + 2)) (mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * M) (2 * (0 + 1))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))
  have := O.add_le_add _ _ _ _ hg (O.add_le_add _ _ _ _ hl hn2)
  rw [K.zero_add, K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  generalize QBinom.sumN K (fun t => mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1))) M = s1
  generalize QBinom.sumN K (fun t => mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0))) M = s0
  generalize QBinom.sumN K (fun t => mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))) M = s2
  generalize mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * M) (2 * 0 + 1)) = w1
  generalize mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * M) (2 * 0)) = w0
  generalize mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * M) (2 * (0 + 1))) = w2
  generalize cN K (2 * p + 3) = a; generalize cN K (2 * p + 2) = b; generalize pwR K Q (4 * p + 5) = u
  lib_ring

theorem termO_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p c N : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) (N + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (mulS K (2 * (c + 1 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1))) N))))) := by
  show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (mulS K (2 * (c + 1) + 1) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) N)
        (wgt K Q (2 * p + 3 + 2 * N) (2 * (c + 1) + 1))))))
    (K.neg (K.mul (cN K (2 * p + 2))
      (mulS K (2 * (c + 1 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1))) N)))))
  rw [mulS_add K, mulS_sum K, mulS_sum K]
  have hs := lin3 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (cN K (2 * p + 2))
    (fun t => mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)))
    (fun t => mulS K (2 * (c + 1 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1)))) N
  have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2)) (mulS K (2 * (c + 1 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1))))))) N) :=
    sumN_nn_lt K O _ N (fun t _ => gOm_nn K O h1 h10 Q hQ0 h4 p c t hc)
  rw [hs] at hg
  have hx : O.le K.zero (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
      (mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * N) (2 * (c + 1) + 1))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
      (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1) (by lib_nat_le)))))
  have := O.add_le_add _ _ _ _ hg hx
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  generalize QBinom.sumN K (fun t => mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))) N = sp
  generalize QBinom.sumN K (fun t => mulS K (2 * (c + 1 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1)))) N = sn
  generalize mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * N) (2 * (c + 1) + 1)) = w
  generalize cN K (2 * p + 3) = a; generalize cN K (2 * p + 2) = b; generalize pwR K Q (4 * p + 5) = u
  lib_ring

/-- odd n, the head diagonal at length L -/
theorem headR (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p L : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (L - (p + 1 + 0))))
          (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))
            (L - (p + 1 + (0 + 1))))))))) := by
  rw [show p + 1 + 0 = p + 0 + 1 by lib_nat, show p + 1 + (0 + 1) = p + 0 + 1 + 1 by lib_nat, HeatLRPairG.sub_succ L (p + 0 + 1)]
  cases L - (p + 0 + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * 0 + 1) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 2)) (K.add (mulS K (2 * 0) K.zero) (mulS K (2 * (0 + 1)) K.zero)))))
    rw [mulS_zero, mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ M =>
    rw [LibNatSub.add_sub_r M 1]
    exact headO_core K O h1 h10 Q hQ0 h4 p M

/-- odd n, a diagonal c + 1 ≤ p at length L -/
theorem rangeO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p L c : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))
          (L - (p + (c + 1) + 1))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (mulS K (2 * (c + 1 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1)))
          (L - (p + 1 + (c + 1 + 1)))))))) := by
  rw [show p + 1 + (c + 1 + 1) = p + (c + 1) + 1 + 1 by lib_nat, HeatLRPairG.sub_succ L (p + (c + 1) + 1)]
  cases L - (p + (c + 1) + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * (c + 1) + 1) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 2)) (mulS K (2 * (c + 1 + 1)) K.zero))))
    rw [mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1]
    exact termO_core K O h1 h10 Q hQ0 h4 p c N hc

/-- **odd n = 2p + 1, 5Q ≤ 4, every length L** -/
theorem lr_odd_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p L : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [QBinom.sumN_shift K _ p, QBinom.sumN_shift K _ (p + 1), QBinom.sumN_shift K _ p]
  have hT := headR K O h1 h10 Q hQ0 h4 p L
  have hD := sumN_nn_lt K O _ p (fun c hc => rangeO K O h1 h10 Q hQ0 h4 p L c hc)
  rw [lin3 K] at hD
  have := O.add_le_add _ _ _ _ hT hD
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  lib_ring

end HeatLRMidO

#print axioms HeatLRMidO.hOm_nn
#print axioms HeatLRMidO.gOm_nn
#print axioms HeatLRMidO.headO_core
#print axioms HeatLRMidO.termO_core
#print axioms HeatLRMidO.headR
#print axioms HeatLRMidO.rangeO
#print axioms HeatLRMidO.lr_odd_mid
