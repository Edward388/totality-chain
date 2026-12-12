/-
  ym/HeatLRMidE — T45, G78m 6f-A′-2d for even n ≥ 2 in the middle range: for n = 2(q+1), 0 ≤ Q, 5Q ≤ 4 and
  every L,
      (2q+3)·4q²C_{2q+3}(L) ≤ (2q+4) Q^{4q+7}·4q²C_{2q+2}(L).
  Diagonals c ≥ 2 keep the groups of HeatLRPair (positive diagonal c against negative diagonal c), now with
  5Q⁵ ≤ 2. Diagonals 0 and 1 are grouped together: the negative diagonal 0 takes the positive diagonal 0 and
  half of the positive diagonal 1 (same range), the negative diagonal 1 takes the other half:
      2·pos₀(t) + pos₁(t) − 2·neg₀(t) ≥ 0,      pos₁(t) − 2·neg₁(t) ≥ 0.
  The first group is B Q³ ≤ A₀ + A₁ Q⁴, proved by the tangent bound
      1875Q⁴ − 2000Q³ + 256 = (5Q − 4)²(75Q² + 40Q + 16) ≥ 0
  and 125Q³ ≤ 64 (needs 16A₁ ≤ 15B and 320B ≤ 625A₀ + 256A₁; the slacks are polynomials in q, t with
  nonnegative coefficients). The second group uses 3Q⁵ ≤ 1.
    domS3               B y ≤ A from 3y ≤ 1 and B ≤ 3A
    tangR               the tangent bound
    gEm_nn, termEm_core, rangeEm    diagonals c + 1 ≥ 1 with the HeatLRPair groups (5Q ≤ 4)
    gA_nn, gB_nn        the two groups of diagonals 0 and 1
    comb                the regrouping identity of diagonals 0 and 1
    pair01              diagonals 0 and 1 at length L
    lr_even_mid         the inequality above
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPairG
import ym.PairNMid
import ym.RingZ
import ym.SecondRingStep

namespace HeatLRMidE

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone PairN PairNW
  HeatLRPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- B y ≤ A from 3y ≤ 1 and B ≤ 3A -/
theorem domS3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A B y : R) (hB : O.le K.zero B)
    (hy : O.le (K.mul (cN K 3) y) K.one) (hN : O.le B (K.mul (cN K 3) A)) : O.le (K.mul B y) A := by
  have c3 := N0CellD.one_le_cN K O h1 3 (by decide)
  apply O.pos_cancel _ _ (cN K 3) (O.le_trans _ _ _ h1 c3) (N0CellD.ne_of_one_le K O h1 h10 _ c3)
  have s := N0CellC.mul_le_l K O _ _ _ hB hy
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hN (N0Close.le_eq K O _ _ ?_))))
  · generalize cN K 3 = c; lib_ring
  · lib_ring
  · generalize cN K 3 = c; lib_ring

/-- the tangent bound: B Q³ ≤ A₀ + A₁ Q⁴ for 0 ≤ Q, 5Q ≤ 4 -/
theorem tangR (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q A0 A1 B d e : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (hA1 : O.le K.zero A1) (hd : O.le K.zero d) (he : O.le K.zero e)
    (eD : K.mul (cN K 15) B = K.add (K.mul (cN K 16) A1) d)
    (eE : K.add (K.mul (cN K 625) A0) (K.mul (cN K 256) A1) = K.add (K.mul (cN K 320) B) e) :
    O.le (K.mul B (pwR K Q 3)) (K.add A0 (K.mul A1 (pwR K Q 4))) := by
  have y0 : O.le K.zero (K.mul (cN K 5) Q) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 5) hQ0
  have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h4 3
  rw [GKS2.pwR_mul K, pw3_cN K, pw3_cN K, show (5 * 5 * 5 : Nat) = 125 from rfl,
    show (4 * 4 * 4 : Nat) = 64 from rfl] at pm
  have T0 := SecondRingStep.sq_nn K O (K.add (K.mul (cN K 5) Q) (K.neg (cN K 4)))
  have T1 : O.le K.zero (K.add (K.add (K.mul (cN K 75) (K.mul Q Q)) (K.mul (cN K 40) Q)) (cN K 16)) := by
    have a1 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 75)
      (O.mul_nonneg _ _ hQ0 hQ0)) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 40) hQ0)) (SU2CharExp.cN_nn K O h1 16)
    rw [K.zero_add, K.zero_add] at a1
    exact a1
  have S1 := O.mul_nonneg _ _ hA1 (O.mul_nonneg _ _ T0 T1)
  have S2 := O.mul_nonneg _ _ hd (AltSum.le_sub K O _ _ pm)
  have S3 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) he
  have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ S1 S2) S3
  rw [K.zero_add, K.zero_add] at S
  have z1 : K.add d (K.neg (K.add (K.mul (cN K 15) B) (K.neg (K.mul (cN K 16) A1)))) = K.zero := by
    rw [eD]; generalize cN K 16 = c; lib_ring
  have z2 : K.add e (K.neg (K.add (K.add (K.mul (cN K 625) A0) (K.mul (cN K 256) A1)) (K.neg (K.mul (cN K 320) B))))
      = K.zero := by
    rw [eE]; generalize cN K 320 = c; lib_ring
  apply ThetaLow.le_of_sub K O
  have c1875 := N0CellD.one_le_cN K O h1 1875 (by decide)
  apply O.pos_cancel _ _ (cN K 1875) (O.le_trans _ _ _ h1 c1875) (N0CellD.ne_of_one_le K O h1 h10 _ c1875)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ S (N0Close.le_eq K O _ _ ?_))
  have key : K.add (K.add (K.mul A1 (K.mul (K.mul (K.add (K.mul (cN K 5) Q) (K.neg (cN K 4)))
        (K.add (K.mul (cN K 5) Q) (K.neg (cN K 4))))
        (K.add (K.add (K.mul (cN K 75) (K.mul Q Q)) (K.mul (cN K 40) Q)) (cN K 16))))
      (K.mul d (K.add (cN K 64) (K.neg (K.mul (cN K 125) (pwR K Q 3)))))) (K.mul (cN K 3) e)
      = K.add (K.mul (K.add (K.add A0 (K.mul A1 (pwR K Q 4))) (K.neg (K.mul B (pwR K Q 3)))) (cN K 1875))
        (K.add (K.mul (K.add (cN K 64) (K.neg (K.mul (cN K 125) (pwR K Q 3))))
            (K.add d (K.neg (K.add (K.mul (cN K 15) B) (K.neg (K.mul (cN K 16) A1))))))
          (K.mul (cN K 3)
            (K.add e (K.neg (K.add (K.add (K.mul (cN K 625) A0) (K.mul (cN K 256) A1)) (K.neg (K.mul (cN K 320) B))))))) := by
    rw [show pwR K Q 4 = K.mul (K.mul (K.mul (K.mul K.one Q) Q) Q) Q from rfl,
      show pwR K Q 3 = K.mul (K.mul (K.mul K.one Q) Q) Q from rfl]
    unfold SU2Char.cN
    ring_z
  rw [key, z1, z2]
  lib_ring

theorem gEm_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p c' t : Nat) (hc : c' + 1 ≤ p) : O.le K.zero (gE K Q p (c' + 1) t) := by
  have f := PairNMid.mid_facts K O h1 h10 Q hQ0 h4
  obtain ⟨d, hd⟩ := LibNatSub.le_ex hc
  subst hd
  have hh : O.le K.zero (funE K t Q (c', d)) := by
    unfold funE
    exact domT K O h1 h10 Q hQ0 f.1 _ _ _ _ 5 (4 * t + 4 * c' + 2)
      (by show 4 * t + 4 * (c' + 1) + 3 = 4 * t + 4 * c' + 2 + 5; lib_nat) f.2.2
      (natFE (c' + 1 + d) (2 * (c' + 1) + d + t) (d + 1 + t))
  rw [funE_id K Q t c' d] at hh
  unfold gE
  rw [show 2 * (c' + 1 + d) + 2 + 2 * t = 2 * (c' + 1 + d + t + 1) by lib_nat,
    show 2 * (c' + 1 + d) + 3 + 2 * t = 2 * (c' + 1 + d + t + 1) + 1 by lib_nat]
  refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
  rw [show mulS K (2 * (c' + 1)) (wgt K Q (2 * (c' + 1 + d + t + 1)) (2 * (c' + 1)))
      = K.mul (cN K 2) (wgt K Q (2 * (c' + 1 + d + t + 1)) (2 * (c' + 1))) from mulS_two K (2 * c' + 1) _,
    mulS_two K (2 * (c' + 1)) _]

theorem termEm_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p c N : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * (c + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))) (N + 1)))))
      (K.neg (K.mul (cN K (2 * p + 1))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) N))))) := by
  show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
      (mulS K (2 * (c + 1)) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))) N)
        (wgt K Q (2 * p + 2 + 2 * N) (2 * (c + 1)))))))
    (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) N)))))
  rw [mulS_add K, mulS_sum K, mulS_sum K]
  have hs := lin3 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (cN K (2 * p + 1))
    (fun t => mulS K (2 * (c + 1)) (wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))))
    (fun t => mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))) N
  have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
      (mulS K (2 * (c + 1)) (wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))))))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)))))) N) :=
    sumN_nn_lt K O _ N (fun t _ => gEm_nn K O h1 h10 Q hQ0 h4 p c t hc)
  rw [hs] at hg
  have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * (c + 1)) (wgt K Q (2 * p + 2 + 2 * N) (2 * (c + 1)))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
      (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.mul_le_mul_left 2 hc) (by lib_nat_le)))))
  have := O.add_le_add _ _ _ _ hg hx
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  generalize QBinom.sumN K (fun t => mulS K (2 * (c + 1)) (wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1)))) N = se
  generalize QBinom.sumN K (fun t => mulS K (2 * (c + 1) + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))) N = so
  generalize mulS K (2 * (c + 1)) (wgt K Q (2 * p + 2 + 2 * N) (2 * (c + 1))) = w
  generalize cN K (2 * p + 2) = a; generalize cN K (2 * p + 1) = b; generalize pwR K Q (4 * p + 3) = u
  lib_ring

/-- even n, one diagonal c + 1 ≥ 1 at length L (5Q ≤ 4) -/
theorem rangeEm (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (p L c : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * (c + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))) (L - (p + (c + 1)))))))
      (K.neg (K.mul (cN K (2 * p + 1))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) (L - (p + (c + 1) + 1))))))) := by
  rw [HeatLRPairG.sub_succ L (p + (c + 1))]
  cases L - (p + (c + 1)) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * (c + 1)) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * (c + 1) + 1) K.zero))))
    rw [mulS_zero, mulS_zero]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1]
    exact termEm_core K O h1 h10 Q hQ0 h4 p c N hc

/-- diagonals 0 and 1, first group: 2·pos₀ + pos₁ − 2·neg₀ ≥ 0 -/
theorem gA_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (q t : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
      (K.add (K.mul (cN K 2) (mulS K (2 * 0) (wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * 0))))
        (mulS K (2 * (0 + 1)) (wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * (0 + 1)))))))
      (K.neg (K.mul (cN K (2 * (q + 1) + 1))
        (K.mul (cN K 2) (mulS K (2 * 0 + 1) (wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * 0 + 1))))))) := by
  have f := PairNMid.mid_facts K O h1 h10 Q hQ0 h4
  show O.le K.zero (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
      (K.add (K.mul (cN K 2) (wgt K Q (2 * (q + 1) + 2 + 2 * t) 0))
        (K.add (wgt K Q (2 * (q + 1) + 2 + 2 * t) 2) (wgt K Q (2 * (q + 1) + 2 + 2 * t) 2)))))
      (K.neg (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 2)
        (K.add (wgt K Q (2 * (q + 1) + 3 + 2 * t) 1) (wgt K Q (2 * (q + 1) + 3 + 2 * t) 1))))))
  rw [PairNW.wgt_eq K Q (2 * (q + 1) + 2 + 2 * t) 0 ((2 * q + 4 + 2 * t) * (2 * q + 4 + 2 * t)) (by lib_nat),
    PairNW.wgt_eq K Q (2 * (q + 1) + 2 + 2 * t) 2 ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)) (by lib_nat),
    PairNW.wgt_eq K Q (2 * (q + 1) + 3 + 2 * t) 1 ((2 * q + 4 + 2 * t) * (2 * q + 6 + 2 * t)) (by lib_nat)]
  rw [show (2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 2 * 2
      = (2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0 + 4 by lib_nat,
    GKS.pwR_add K Q ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0) 4,
    show (2 * (q + 1) + 3 + 2 * t) * (2 * (q + 1) + 3 + 2 * t) + 1 * 1
      = 4 * (q + 1) + 3 + ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0 + (4 * t + 3)) by lib_nat,
    GKS.pwR_add K Q (4 * (q + 1) + 3),
    GKS.pwR_add K Q ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0) (4 * t + 3),
    GKS.pwR_add K Q (4 * t) 3]
  have hPE := ThetaDup5.pw_nn K O Q hQ0 h1 ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0)
  generalize pwR K Q ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 0 * 0) = PE at hPE ⊢
  have hu := ThetaDup5.pw_nn K O Q hQ0 h1 (4 * (q + 1) + 3)
  have p3 := ThetaDup5.pw_nn K O Q hQ0 h1 3
  have pd := HeatClass.pw_le_one K O Q hQ0 f.1 (4 * t)
  have q1 : O.le (K.mul (pwR K Q (4 * t)) (pwR K Q 3)) (pwR K Q 3) := by
    have := O.mul_le_mul_right _ _ _ pd p3
    rw [K.one_mul] at this
    exact this
  have c2 := SU2CharExp.cN_nn K O h1 2
  have hA1 : O.le K.zero (K.mul (cN K 2) (K.mul (cN K (2 * (q + 1) + 2)) (cN K ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t))))) :=
    O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
  have hB : O.le K.zero (K.mul (cN K 4) (K.mul (cN K (2 * (q + 1) + 1)) (cN K ((2 * q + 4 + 2 * t) * (2 * q + 6 + 2 * t))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
  have T := tangR K O h1 h10 Q
    (K.mul (cN K 2) (K.mul (cN K (2 * (q + 1) + 2)) (cN K ((2 * q + 4 + 2 * t) * (2 * q + 4 + 2 * t)))))
    (K.mul (cN K 2) (K.mul (cN K (2 * (q + 1) + 2)) (cN K ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)))))
    (K.mul (cN K 4) (K.mul (cN K (2 * (q + 1) + 1)) (cN K ((2 * q + 4 + 2 * t) * (2 * q + 6 + 2 * t)))))
    (cN K (2784 + 1552 * t + 208 * (t * t) + 3664 * q + 1792 * (q * t) + 224 * (q * (t * t)) + 1584 * (q * q)
      + 448 * (q * (q * t)) + 224 * (q * (q * q))))
    (cN K (12416 + 35968 * t + 12832 * (t * t) + 26816 * q + 30848 * (q * t) + 3856 * (q * (t * t)) + 18016 * (q * q)
      + 7712 * (q * (q * t)) + 3856 * (q * (q * q))))
    hQ0 h4 hA1 (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)
    (by repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
        unfold SU2Char.cN
        ring_z)
    (by repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
        unfold SU2Char.cN
        ring_z)
  have T2 := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ hB q1) T
  have S := O.mul_nonneg _ _ (O.mul_nonneg _ _ hu hPE) (AltSum.le_sub K O _ _ T2)
  refine O.le_trans _ _ _ S (N0Close.le_eq K O _ _ ?_)
  generalize pwR K Q (4 * (q + 1) + 3) = u; generalize pwR K Q 4 = p4; generalize pwR K Q (4 * t) = p4t
  generalize pwR K Q 3 = y3
  generalize cN K (2 * (q + 1) + 2) = a; generalize cN K (2 * (q + 1) + 1) = b
  generalize cN K ((2 * q + 4 + 2 * t) * (2 * q + 4 + 2 * t)) = x0
  generalize cN K ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)) = x2
  generalize cN K ((2 * q + 4 + 2 * t) * (2 * q + 6 + 2 * t)) = x1
  unfold SU2Char.cN
  ring_z

/-- diagonals 0 and 1, second group: pos₁ − 2·neg₁ ≥ 0 -/
theorem gB_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (q t : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
      (mulS K (2 * (0 + 1)) (wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * (0 + 1))))))
      (K.neg (K.mul (cN K (2 * (q + 1) + 1))
        (K.mul (cN K 2) (mulS K (2 * (0 + 1) + 1) (wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * (0 + 1) + 1))))))) := by
  have f := PairNMid.mid_facts K O h1 h10 Q hQ0 h4
  show O.le K.zero (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
      (K.add (wgt K Q (2 * (q + 1) + 2 + 2 * t) 2) (wgt K Q (2 * (q + 1) + 2 + 2 * t) 2))))
      (K.neg (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 2)
        (K.add (wgt K Q (2 * (q + 1) + 3 + 2 * t) 3) (wgt K Q (2 * (q + 1) + 3 + 2 * t) 3))))))
  rw [PairNW.wgt_eq K Q (2 * (q + 1) + 2 + 2 * t) 2 ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)) (by lib_nat),
    PairNW.wgt_eq K Q (2 * (q + 1) + 3 + 2 * t) 3 ((2 * q + 2 + 2 * t) * (2 * q + 8 + 2 * t)) (by lib_nat)]
  rw [show (2 * (q + 1) + 3 + 2 * t) * (2 * (q + 1) + 3 + 2 * t) + 3 * 3
      = 4 * (q + 1) + 3 + ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 2 * 2 + (4 * t + 2 + 5)) by lib_nat,
    GKS.pwR_add K Q (4 * (q + 1) + 3),
    GKS.pwR_add K Q ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 2 * 2) (4 * t + 2 + 5),
    GKS.pwR_add K Q (4 * t + 2) 5]
  have hPE := ThetaDup5.pw_nn K O Q hQ0 h1 ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 2 * 2)
  generalize pwR K Q ((2 * (q + 1) + 2 + 2 * t) * (2 * (q + 1) + 2 + 2 * t) + 2 * 2) = PE at hPE ⊢
  have hu := ThetaDup5.pw_nn K O Q hQ0 h1 (4 * (q + 1) + 3)
  have p5 := ThetaDup5.pw_nn K O Q hQ0 h1 5
  have pd := HeatClass.pw_le_one K O Q hQ0 f.1 (4 * t + 2)
  have q1 : O.le (K.mul (pwR K Q (4 * t + 2)) (pwR K Q 5)) (pwR K Q 5) := by
    have := O.mul_le_mul_right _ _ _ pd p5
    rw [K.one_mul] at this
    exact this
  have hy : O.le (K.mul (cN K 3) (K.mul (pwR K Q (4 * t + 2)) (pwR K Q 5))) K.one :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 3) q1) f.2.1
  have core : 2 * ((2 * q + 3) * (2 * q + 8 + 2 * t)) ≤ 3 * ((2 * q + 4) * (2 * q + 6 + 2 * t)) := by lib_nat_le
  have nat : 4 * ((2 * (q + 1) + 1) * ((2 * q + 2 + 2 * t) * (2 * q + 8 + 2 * t)))
      ≤ 3 * (2 * ((2 * (q + 1) + 2) * ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)))) := by
    have s := Nat.mul_le_mul_left (2 * (2 * q + 2 + 2 * t)) core
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s (Nat.le_of_eq (by lib_nat)))
  have hN := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K 4, SU2CharExp.cN_mul K (2 * (q + 1) + 1), SU2CharExp.cN_mul K 3, SU2CharExp.cN_mul K 2,
    SU2CharExp.cN_mul K (2 * (q + 1) + 2)] at hN
  have hB : O.le K.zero (K.mul (cN K 4) (K.mul (cN K (2 * (q + 1) + 1)) (cN K ((2 * q + 2 + 2 * t) * (2 * q + 8 + 2 * t))))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
  have T := domS3 K O h1 h10 _ _ _ hB hy hN
  have S := O.mul_nonneg _ _ (O.mul_nonneg _ _ hu hPE) (AltSum.le_sub K O _ _ T)
  refine O.le_trans _ _ _ S (N0Close.le_eq K O _ _ ?_)
  generalize pwR K Q (4 * (q + 1) + 3) = u; generalize pwR K Q 5 = p5; generalize pwR K Q (4 * t + 2) = p4t
  generalize cN K (2 * (q + 1) + 2) = a; generalize cN K (2 * (q + 1) + 1) = b
  generalize cN K ((2 * q + 2 + 2 * t) * (2 * q + 6 + 2 * t)) = x2
  generalize cN K ((2 * q + 2 + 2 * t) * (2 * q + 8 + 2 * t)) = x3
  unfold SU2Char.cN
  ring_z

/-- regrouping of diagonals 0 and 1 (twice the sum) -/
theorem comb (a u b : R) (x y z w : Nat → R) (N : Nat) :
    K.mul (cN K 2) (K.add (K.add (K.mul a (K.mul u (QBinom.sumN K x (N + 1 + 1)))) (K.neg (K.mul b (QBinom.sumN K z (N + 1)))))
      (K.add (K.mul a (K.mul u (QBinom.sumN K y (N + 1)))) (K.neg (K.mul b (QBinom.sumN K w N)))))
    = K.add (K.add
        (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (K.add (K.mul (cN K 2) (x t)) (y t))))
          (K.neg (K.mul b (K.mul (cN K 2) (z t))))) (N + 1))
        (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (y t))) (K.neg (K.mul b (K.mul (cN K 2) (w t))))) N))
      (K.add (K.mul (cN K 2) (K.mul a (K.mul u (x (N + 1))))) (K.mul a (K.mul u (y N)))) := by
  rw [lin3 K a u b (fun t => K.add (K.mul (cN K 2) (x t)) (y t)) (fun t => K.mul (cN K 2) (z t)) (N + 1),
    lin3 K a u b y (fun t => K.mul (cN K 2) (w t)) N,
    QBinom.sumN_add K (fun t => K.mul (cN K 2) (x t)) y (N + 1),
    QBinom.sumN_mul K (cN K 2) x (N + 1), QBinom.sumN_mul K (cN K 2) z (N + 1), QBinom.sumN_mul K (cN K 2) w N]
  rw [show QBinom.sumN K x (N + 1 + 1) = K.add (QBinom.sumN K x (N + 1)) (x (N + 1)) from rfl,
    show QBinom.sumN K y (N + 1) = K.add (QBinom.sumN K y N) (y N) from rfl]
  generalize QBinom.sumN K x (N + 1) = sx; generalize QBinom.sumN K y N = sy; generalize QBinom.sumN K z (N + 1) = sz
  generalize QBinom.sumN K w N = sw; generalize x (N + 1) = xl; generalize y N = yl
  rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
  lib_ring

theorem s0 (f : Nat → R) : QBinom.sumN K f 0 = K.zero := rfl

/-- diagonals 0 and 1 at length L -/
theorem pair01 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (q L : Nat) :
    O.le K.zero (K.add
      (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
          (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * 0)) (L - (q + 1 + 0))))))
        (K.neg (K.mul (cN K (2 * (q + 1) + 1))
          (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * 0 + 1)) (L - (q + 1 + 0 + 1)))))))
      (K.add (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
          (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * (0 + 1)))
            (L - (q + 1 + (0 + 1)))))))
        (K.neg (K.mul (cN K (2 * (q + 1) + 1))
          (mulS K (2 * (0 + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * (0 + 1) + 1))
            (L - (q + 1 + (0 + 1) + 1)))))))) := by
  rw [show q + 1 + (0 + 1) = q + 1 + 0 + 1 by lib_nat, HeatLRPairG.sub_succ L (q + 1 + 0 + 1),
    HeatLRPairG.sub_succ L (q + 1 + 0)]
  have ha := SU2CharExp.cN_nn K O h1 (2 * (q + 1) + 2)
  have hu := ThetaDup5.pw_nn K O Q hQ0 h1 (4 * (q + 1) + 3)
  cases L - (q + 1 + 0) with
  | zero =>
    rw [show (0 : Nat) - 1 = 0 from rfl, s0 K, s0 K, s0 K, s0 K, HeatAsm.mulS_zero K, HeatAsm.mulS_zero K,
      HeatAsm.mulS_zero K, HeatAsm.mulS_zero K]
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    cases N with
    | zero =>
      rw [LibNatSub.add_sub_r 0 1, s0 K, s0 K, s0 K, HeatAsm.mulS_zero K,
        HeatAsm.mulS_zero K, HeatAsm.mulS_zero K]
      have hp := O.mul_nonneg _ _ ha (O.mul_nonneg _ _ hu (mulS_nn K O (2 * 0) _ (sumN_nn_lt K O _ (0 + 1)
        (fun j _ => wgt_nn K O h1 Q hQ0 (2 * (q + 1) + 2 + 2 * j) (2 * 0) (Nat.zero_le _)))))
      refine O.le_trans _ _ _ hp (N0Close.le_eq K O _ _ ?_)
      lib_ring
    | succ N =>
      rw [LibNatSub.add_sub_r (N + 1) 1, LibNatSub.add_sub_r N 1]
      rw [mulS_sum K, mulS_sum K, mulS_sum K, mulS_sum K]
      have hc := comb K (cN K (2 * (q + 1) + 2)) (pwR K Q (4 * (q + 1) + 3)) (cN K (2 * (q + 1) + 1))
        (fun t => mulS K (2 * 0) (wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * 0)))
        (fun t => mulS K (2 * (0 + 1)) (wgt K Q (2 * (q + 1) + 2 + 2 * t) (2 * (0 + 1))))
        (fun t => mulS K (2 * 0 + 1) (wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * 0 + 1)))
        (fun t => mulS K (2 * (0 + 1) + 1) (wgt K Q (2 * (q + 1) + 3 + 2 * t) (2 * (0 + 1) + 1))) N
      have nA := sumN_nn_lt K O _ (N + 1) (fun t _ => gA_nn K O h1 h10 Q hQ0 h4 q t)
      have nB := sumN_nn_lt K O _ N (fun t _ => gB_nn K O h1 h10 Q hQ0 h4 q t)
      have c2 := SU2CharExp.cN_nn K O h1 2
      have l1 : O.le K.zero (K.mul (cN K 2) (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
          (mulS K (2 * 0) (wgt K Q (2 * (q + 1) + 2 + 2 * (N + 1)) (2 * 0)))))) :=
        O.mul_nonneg _ _ c2 (O.mul_nonneg _ _ ha (O.mul_nonneg _ _ hu (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))))
      have l2 : O.le K.zero (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
          (mulS K (2 * (0 + 1)) (wgt K Q (2 * (q + 1) + 2 + 2 * N) (2 * (0 + 1)))))) :=
        O.mul_nonneg _ _ ha (O.mul_nonneg _ _ hu (mulS_nn K O _ _ (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le))))
      have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ nA nB) (O.add_le_add _ _ _ _ l1 l2)
      rw [K.zero_add, K.zero_add] at S
      have c2' := N0CellD.one_le_cN K O h1 2 (by decide)
      apply O.pos_cancel _ _ (cN K 2) (O.le_trans _ _ _ h1 c2') (N0CellD.ne_of_one_le K O h1 h10 _ c2')
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ S (N0Close.le_eq K O _ _ ?_))
      exact hc.symm.trans (K.mul_comm _ _)

/-- **even n = 2(q+1), 5Q ≤ 4, every length L** -/
theorem lr_even_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (q L : Nat) :
    O.le (K.mul (cN K (2 * (q + 1) + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1) + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (q + 1))) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (q + 1) L, HeatAsmG.cgc_oddG K Q (q + 1) L]
  apply ThetaLow.le_of_sub K O
  rw [← lin3 K (cN K (2 * (q + 1) + 2)) (pwR K Q (4 * (q + 1) + 3)) (cN K (2 * (q + 1) + 1))]
  rw [QBinom.sumN_shift K _ (q + 1), QBinom.sumN_shift K _ q]
  have h01 := pair01 K O h1 h10 Q hQ0 h4 q L
  have hR := sumN_nn_lt K O _ q (fun c hc => rangeEm K O h1 h10 Q hQ0 h4 (q + 1) L (c + 1) (Nat.succ_le_succ hc))
  have := O.add_le_add _ _ _ _ h01 hR
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  lib_ring

end HeatLRMidE

#print axioms HeatLRMidE.domS3
#print axioms HeatLRMidE.tangR
#print axioms HeatLRMidE.gEm_nn
#print axioms HeatLRMidE.termEm_core
#print axioms HeatLRMidE.rangeEm
#print axioms HeatLRMidE.gA_nn
#print axioms HeatLRMidE.gB_nn
#print axioms HeatLRMidE.comb
#print axioms HeatLRMidE.s0
#print axioms HeatLRMidE.pair01
#print axioms HeatLRMidE.lr_even_mid
