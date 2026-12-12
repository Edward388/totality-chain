/-
  ym/HeatLRPairO — T45, G78m 6f-A′-2d (box truncation, odd n): for n = 2p + 1, 0 ≤ Q, 10Q ≤ 7 and every
  length L = 2(p+1) + (r+1),
      (2p+2)·4q²C_{2p+2}(L) ≤ (2p+3) Q^{4p+5}·4q²C_{2p+1}(L).
  Positive diagonal c (δ = 2c+1, HeatAsmO.cgc_odd) is matched with negative diagonal c+1 (δ′ = 2c+2,
  HeatAsm.cgc_even at p+1); the head (c = 0) also takes the negative diagonal 0. Ranges: negative diagonal c+1
  has one t fewer than positive diagonal c, so every negative term has its partner (PairN groups via
  PairNW.headO_id / funO_id) and one positive term per diagonal is left over; on the head diagonal the last t
  only loses its δ′ = ±2 part.
    succ_sub_succ'    (p+1) − (c+1) = p − c
    lin4              Σ (a(u f) − b(g + h)) = a(u Σf) − b(Σg + Σh)
    hO, hO_nn         head group;  gO, gO_nn  diagonal c ≥ 1 group
    headT_nn, termO_nn   one diagonal
    lr_odd_small      the inequality above
  Lean 4 core only, no axioms.
-/
import ym.HeatLRPair

namespace HeatLRPairO

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone PairN PairNW
  HeatLRPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem succ_sub_succ' (p : Nat) : ∀ c, (p + 1) - (c + 1) = p - c
  | 0 => rfl
  | c + 1 => by
    show Nat.pred ((p + 1) - (c + 1)) = Nat.pred (p - c)
    rw [succ_sub_succ' p c]

theorem lin4 (a u b : R) (f g h : Nat → R) : ∀ N,
    QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (g t) (h t))))) N
      = K.add (K.mul a (K.mul u (QBinom.sumN K f N))) (K.neg (K.mul b (K.add (QBinom.sumN K g N) (QBinom.sumN K h N))))
  | 0 => by
    show K.zero = K.add (K.mul a (K.mul u K.zero)) (K.neg (K.mul b (K.add K.zero K.zero)))
    lib_ring
  | N + 1 => by
    show K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (g t) (h t))))) N)
        (K.add (K.mul a (K.mul u (f N))) (K.neg (K.mul b (K.add (g N) (h N)))))
      = K.add (K.mul a (K.mul u (K.add (QBinom.sumN K f N) (f N))))
          (K.neg (K.mul b (K.add (K.add (QBinom.sumN K g N) (g N)) (K.add (QBinom.sumN K h N) (h N)))))
    rw [lin4 a u b f g h N]
    generalize QBinom.sumN K f N = sf; generalize QBinom.sumN K g N = sg; generalize QBinom.sumN K h N = sh
    generalize f N = x; generalize g N = y; generalize h N = z
    lib_ring

/-- head group: positive diagonal 0 against negative diagonals 0 and 1 -/
def hO (Q : R) (p t : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * 0 + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)))))
    (K.neg (K.mul (cN K (2 * p + 2)) (K.add (mulS K (2 * 0) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)))
      (mulS K (2 * (0 + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))))))

/-- diagonal group: positive diagonal c against negative diagonal c + 1 -/
def gO (Q : R) (p c t : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))
    (K.neg (K.mul (cN K (2 * p + 2)) (mulS K (2 * (c + 1)) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))))))

theorem hO_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p t : Nat) : O.le K.zero (hO K Q p t) := by
  have f := small_facts K O h1 h10 Q hQ0 h7
  have hh : O.le K.zero (headO K p t Q) := by
    unfold headO
    exact domS15 K O h1 h10 Q hQ0 f.1 h7 f.2.2 _ _ _ _ _ (natOS p t)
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

theorem gO_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p c t : Nat) (hc : c + 1 ≤ p) : O.le K.zero (gO K Q p (c + 1) t) := by
  have f := small_facts K O h1 h10 Q hQ0 h7
  obtain ⟨d, hd⟩ := LibNatSub.le_ex hc
  subst hd
  have hh : O.le K.zero (funO K t Q (c, d)) := by
    unfold funO
    exact domT K O h1 h10 Q hQ0 f.1 _ _ _ _ 3 (4 * t + 4 * (c + 1) + 2) rfl f.2.1
      (natFO (c + 1 + d) (2 * (c + 1) + d + t + 1) (d + 1 + t))
  rw [funO_id K Q t c d] at hh
  unfold gO
  rw [show 2 * (c + 1 + d) + 3 + 2 * t = 2 * (c + 1 + d + t + 1) + 1 by lib_nat,
    show 2 * (c + 1 + d + 1) + 2 + 2 * t = 2 * (c + 1 + d + t + 1) + 2 by lib_nat]
  refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
  rw [mulS_two K (2 * (c + 1)) _,
    show mulS K (2 * (c + 1 + 1)) (wgt K Q (2 * (c + 1 + d + t + 1) + 2) (2 * (c + 1 + 1)))
      = K.mul (cN K 2) (wgt K Q (2 * (c + 1 + d + t + 1) + 2) (2 * (c + 1 + 1))) from mulS_two K (2 * (c + 1) + 1) _]

/-- the head diagonal -/
theorem headT_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p r : Nat) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (r + 1 + 1 + (p - 0))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (mulS K (2 * 0) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (r + 1 + (p + 1 - 0))))
          (mulS K (2 * (0 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (0 + 1)))
            (r + 1 + (p + 1 - (0 + 1))))))))) := by
  rw [succ_sub_succ' p 0, show r + 1 + 1 + (p - 0) = r + 1 + (p - 0) + 1 by lib_nat,
    show r + 1 + (p + 1 - 0) = r + 1 + (p - 0) + 1 from rfl]
  generalize r + 1 + (p - 0) = M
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

/-- a diagonal c + 1 ≤ p: positive diagonal c+1 against negative diagonal c+2 -/
theorem termO_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p r c : Nat) (hc : c + 1 ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (mulS K (2 * (c + 1) + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1))
          (r + 1 + 1 + (p - (c + 1)))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (mulS K (2 * (c + 1 + 1)) (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1 + 1)))
          (r + 1 + (p + 1 - (c + 1 + 1)))))))) := by
  rw [succ_sub_succ' p (c + 1), show r + 1 + 1 + (p - (c + 1)) = r + 1 + (p - (c + 1)) + 1 by lib_nat]
  generalize r + 1 + (p - (c + 1)) = N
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

/-- **6f-A′-2d (odd n = 2p + 1)**: for 0 ≤ Q, 10Q ≤ 7 and every length L = 2(p+1) + (r+1),
    (2p+2)·4q²C_{2p+2}(L) ≤ (2p+3) Q^{4p+5}·4q²C_{2p+1}(L) -/
theorem lr_odd_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p r : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q (2 * (p + 1) + (r + 1))) (hl K Q (2 * (p + 1) + (r + 1))) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q (2 * (p + 1) + (r + 1))) (hl K Q (2 * (p + 1) + (r + 1))) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  have he := HeatAsm.cgc_even K Q (p + 1) r
  rw [show 2 * (p + 1) + 1 + r = 2 * (p + 1) + (r + 1) by lib_nat] at he
  rw [HeatAsmO.cgc_odd K Q p (r + 1), he]
  apply ThetaLow.le_of_sub K O
  rw [QBinom.sumN_shift K _ p, QBinom.sumN_shift K _ (p + 1), QBinom.sumN_shift K _ p]
  have hT := headT_nn K O h1 h10 Q hQ0 h7 p r
  have hD := sumN_nn_lt K O _ p (fun c hc => termO_nn K O h1 h10 Q hQ0 h7 p r c hc)
  rw [lin3 K] at hD
  have := O.add_le_add _ _ _ _ hT hD
  rw [K.zero_add] at this
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  lib_ring

end HeatLRPairO

#print axioms HeatLRPairO.succ_sub_succ'
#print axioms HeatLRPairO.lin4
#print axioms HeatLRPairO.hO_nn
#print axioms HeatLRPairO.gO_nn
#print axioms HeatLRPairO.headT_nn
#print axioms HeatLRPairO.termO_nn
#print axioms HeatLRPairO.lr_odd_small
