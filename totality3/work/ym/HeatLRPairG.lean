/-
  ym/HeatLRPairG — T45, G78m 6f-A′-2d at every truncation length: with the all-L formulas of HeatAsmG,
  for 0 ≤ Q, 10Q ≤ 7, every n and every L,
      (n+1)·4q²C_{n+1}(L) ≤ (n+2) Q^{2n+3}·4q²C_n(L).
  A diagonal whose positive range is 0 is empty; otherwise the negative range is one less (L − (a+1) = (L − a) − 1)
  and the groups of HeatLRPair / HeatLRPairO apply (core lemmas with a free length N).
    termE_core, headO_core, termO_core   one diagonal at length N
    rangeE, headR, rangeO                one diagonal at length L
    lr_even_G, lr_odd_G                  the inequality for n = 2p and n = 2p + 1
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairO
import ym.HeatAsmG

namespace HeatLRPairG

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone PairN PairNW
  HeatLRPair HeatLRPairO

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem termE_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p c N : Nat) (hc : c ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (N + 1)))))
      (K.neg (K.mul (cN K (2 * p + 1))
        (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) N))))) := by
  show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
      (mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) N)
        (wgt K Q (2 * p + 2 + 2 * N) (2 * c))))))
    (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) N)))))
  rw [mulS_add K, mulS_sum K, mulS_sum K]
  have hs := lin3 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (cN K (2 * p + 1))
    (fun t => mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c)))
    (fun t => mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))) N
  have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
      (mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c)))))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))) N) :=
    sumN_nn_lt K O _ N (fun t _ => gE_nn K O h1 h10 Q hQ0 h7 p c t hc)
  rw [hs] at hg
  have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * N) (2 * c))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
      (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.mul_le_mul_left 2 hc) (by lib_nat_le)))))
  have := O.add_le_add _ _ _ _ hg hx
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  generalize QBinom.sumN K (fun t => mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c))) N = se
  generalize QBinom.sumN K (fun t => mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))) N = so
  generalize mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * N) (2 * c)) = w
  generalize cN K (2 * p + 2) = a; generalize cN K (2 * p + 1) = b; generalize pwR K Q (4 * p + 3) = u
  lib_ring

theorem headO_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p M : Nat) :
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
    sumN_nn_lt K O _ M (fun t _ => hO_nn K O h1 h10 Q hQ0 h7 p t)
  rw [hs] at hg
  have hl := hO_nn K O h1 h10 Q hQ0 h7 p M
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
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p c N : Nat) (hc : c + 1 ≤ p) :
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
    sumN_nn_lt K O _ N (fun t _ => gO_nn K O h1 h10 Q hQ0 h7 p c t hc)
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

theorem sub_succ (L a : Nat) : L - (a + 1) = L - a - 1 := (LibNatSub.sub_sub' L a 1).symm

/-- even n, one diagonal at length L -/
theorem rangeE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p L c : Nat) (hc : c ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c))))))
      (K.neg (K.mul (cN K (2 * p + 1))
        (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1))))))) := by
  rw [sub_succ L (p + c)]
  cases L - (p + c) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) K.zero))))
    rw [mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1]
    exact termE_core K O h1 h10 Q hQ0 h7 p c N hc

/-- odd n, the head diagonal at length L -/
theorem headR (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p L : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (L - (p + 1 + 0))))
          (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))
            (L - (p + 1 + (0 + 1))))))))) := by
  rw [show p + 1 + 0 = p + 0 + 1 by lib_nat, show p + 1 + (0 + 1) = p + 0 + 1 + 1 by lib_nat, sub_succ L (p + 0 + 1)]
  cases L - (p + 0 + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * 0 + 1) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 2)) (K.add (mulS K (2 * 0) K.zero) (mulS K (2 * (0 + 1)) K.zero)))))
    rw [mulS_zero, mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ M =>
    rw [LibNatSub.add_sub_r M 1]
    exact headO_core K O h1 h10 Q hQ0 h7 p M

/-- odd n, a diagonal c + 1 ≤ p at length L -/
theorem rangeO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p L c : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))
          (L - (p + (c + 1) + 1))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (mulS K (2 * (c + 1 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1)))
          (L - (p + 1 + (c + 1 + 1)))))))) := by
  rw [show p + 1 + (c + 1 + 1) = p + (c + 1) + 1 + 1 by lib_nat, sub_succ L (p + (c + 1) + 1)]
  cases L - (p + (c + 1) + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * (c + 1) + 1) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 2)) (mulS K (2 * (c + 1 + 1)) K.zero))))
    rw [mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1]
    exact termO_core K O h1 h10 Q hQ0 h7 p c N hc

/-- **6f-A′-2d (even n = 2p), every length L** -/
theorem lr_even_G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p L : Nat) :
    O.le (K.mul (cN K (2 * p + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q p L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [← lin3 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (cN K (2 * p + 1))]
  exact sumN_nn_lt K O _ (p + 1) (fun c hc => rangeE K O h1 h10 Q hQ0 h7 p L c (Nat.le_of_lt_succ hc))

/-- **6f-A′-2d (odd n = 2p + 1), every length L** -/
theorem lr_odd_G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p L : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [QBinom.sumN_shift K _ p, QBinom.sumN_shift K _ (p + 1), QBinom.sumN_shift K _ p]
  have hT := headR K O h1 h10 Q hQ0 h7 p L
  have hD := sumN_nn_lt K O _ p (fun c hc => rangeO K O h1 h10 Q hQ0 h7 p L c hc)
  rw [lin3 K] at hD
  have := O.add_le_add _ _ _ _ hT hD
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  lib_ring

end HeatLRPairG

#print axioms HeatLRPairG.termE_core
#print axioms HeatLRPairG.headO_core
#print axioms HeatLRPairG.termO_core
#print axioms HeatLRPairG.sub_succ
#print axioms HeatLRPairG.rangeE
#print axioms HeatLRPairG.headR
#print axioms HeatLRPairG.rangeO
#print axioms HeatLRPairG.lr_even_G
#print axioms HeatLRPairG.lr_odd_G
