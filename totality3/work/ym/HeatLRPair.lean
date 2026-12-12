/-
  ym/HeatLRPair — T45, G78m 6f-A′-2d (box truncation, even n): the heat-product LR inequality at every
  truncation length,
      (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)        (n = 2p, L = 2p + 2 + r′, 4q² factor kept),
  for 0 ≤ Q, 10Q ≤ 7 — this lifts heat-lr-upper (16Q⁶ ≤ 1) / HeatUpperLR2 (2Q ≤ 1) to Q ≤ 0.7 for even n.
  Proof: HeatAsm.cgc_even / HeatAsmO.cgc_odd write both sides as Σ_{c≤p} μ Σ_t wgt; for each diagonal c the
  negative terms (t < N) are matched with the positive terms of the same t (one step inward, the PairN groups,
  via PairNW.headE_id / funE_id), and the positive term t = N has no partner.
    gE p c t          the matched group (2p+2)Q^{4p+3} μ_{2c} wgt(2p+2+2t, 2c) − (2p+1) μ_{2c+1} wgt(2p+3+2t, 2c+1)
    gE_nn             10Q ≤ 7, c ≤ p ⇒ 0 ≤ gE p c t
    term_nn           one diagonal: Σ_{t<N} groups + the unmatched positive term ≥ 0
    lr_even_small     the inequality above
  Lean 4 core only, no axioms.
-/
import ym.PairNW
import ym.HeatAsmO
import lib.NatSub

namespace HeatLRPair

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone PairN PairNW

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumN_nn_lt (f : Nat → R) : ∀ n, (∀ j, j < n → O.le K.zero (f j)) → O.le K.zero (QBinom.sumN K f n)
  | 0, _ => O.le_refl _
  | n + 1, h => by
    have := O.add_le_add _ _ _ _ (sumN_nn_lt f n (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))
    rw [K.zero_add] at this
    exact this

theorem lin3 (a u b : R) (f g : Nat → R) : ∀ N,
    QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (g t)))) N
      = K.add (K.mul a (K.mul u (QBinom.sumN K f N))) (K.neg (K.mul b (QBinom.sumN K g N)))
  | 0 => by
    show K.zero = K.add (K.mul a (K.mul u K.zero)) (K.neg (K.mul b K.zero))
    lib_ring
  | N + 1 => by
    show K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (g t)))) N)
        (K.add (K.mul a (K.mul u (f N))) (K.neg (K.mul b (g N))))
      = K.add (K.mul a (K.mul u (K.add (QBinom.sumN K f N) (f N)))) (K.neg (K.mul b (K.add (QBinom.sumN K g N) (g N))))
    rw [lin3 a u b f g N]
    generalize QBinom.sumN K f N = sf; generalize QBinom.sumN K g N = sg; generalize f N = x; generalize g N = y
    lib_ring

theorem mulS_add (D : Nat) (a b : R) : mulS K D (K.add a b) = K.add (mulS K D a) (mulS K D b) := by
  cases D with
  | zero => rfl
  | succ D =>
    show K.add (K.add a b) (K.add a b) = K.add (K.add a a) (K.add b b)
    lib_ring

theorem mulS_sum (D : Nat) (f : Nat → R) : ∀ n,
    mulS K D (QBinom.sumN K f n) = QBinom.sumN K (fun t => mulS K D (f t)) n
  | 0 => HeatAsm.mulS_zero K D
  | n + 1 => by
    show mulS K D (K.add (QBinom.sumN K f n) (f n)) = K.add (QBinom.sumN K (fun t => mulS K D (f t)) n) (mulS K D (f n))
    rw [mulS_add K D, mulS_sum D f n]

theorem mulS_nn (D : Nat) (a : R) (ha : O.le K.zero a) : O.le K.zero (mulS K D a) := by
  cases D with
  | zero => exact ha
  | succ D =>
    show O.le K.zero (K.add a a)
    have := O.add_le_add _ _ _ _ ha ha
    rw [K.zero_add] at this
    exact this

theorem mulS_two (D : Nat) (a : R) : mulS K (D + 1) a = K.mul (cN K 2) a := by
  show K.add a a = K.mul (cN K 2) a
  rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
  lib_ring

theorem wgt_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (M d : Nat) (h : d ≤ M) :
    O.le K.zero (wgt K Q M d) := by
  unfold HeatR.wgt
  exact O.mul_nonneg _ _ (AltSum.le_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul h h)))
    (ThetaDup5.pw_nn K O Q hQ h1 _)

/-- the matched group of diagonal c, outer index t -/
def gE (Q : R) (p c t : Nat) : R :=
  K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c)))))
    (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))

theorem gE_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p c t : Nat) (hc : c ≤ p) : O.le K.zero (gE K Q p c t) := by
  have f := small_facts K O h1 h10 Q hQ0 h7
  cases c with
  | zero =>
    have hh : O.le K.zero (headE K p t Q) := by
      unfold headE
      exact domT K O h1 h10 Q hQ0 f.1 _ _ _ _ 3 (4 * t) rfl f.2.1 (natE p t)
    rw [headE_id K Q p t] at hh
    unfold gE
    rw [show 2 * p + 2 + 2 * t = 2 * (p + t + 1) by lib_nat, show 2 * p + 3 + 2 * t = 2 * (p + t + 1) + 1 by lib_nat]
    refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
    show _ = K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (wgt K Q (2 * (p + t + 1)) 0)))
      (K.neg (K.mul (cN K (2 * p + 1)) (K.add (wgt K Q (2 * (p + t + 1) + 1) 1) (wgt K Q (2 * (p + t + 1) + 1) 1))))
    rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
    generalize wgt K Q (2 * (p + t + 1)) 0 = w0; generalize wgt K Q (2 * (p + t + 1) + 1) 1 = w1
    generalize cN K (2 * p + 2) = a; generalize cN K (2 * p + 1) = b; generalize pwR K Q (4 * p + 3) = u
    lib_ring
  | succ c' =>
    obtain ⟨d, hd⟩ := LibNatSub.le_ex hc
    subst hd
    have hh : O.le K.zero (funE K t Q (c', d)) := by
      unfold funE
      exact domT K O h1 h10 Q hQ0 f.1 _ _ _ _ 3 (4 * t + 4 * (c' + 1)) rfl f.2.1
        (natFE (c' + 1 + d) (2 * (c' + 1) + d + t) (d + 1 + t))
    rw [funE_id K Q t c' d] at hh
    unfold gE
    rw [show 2 * (c' + 1 + d) + 2 + 2 * t = 2 * (c' + 1 + d + t + 1) by lib_nat,
      show 2 * (c' + 1 + d) + 3 + 2 * t = 2 * (c' + 1 + d + t + 1) + 1 by lib_nat]
    refine O.le_trans _ _ _ hh (N0Close.le_eq K O _ _ ?_)
    rw [show mulS K (2 * (c' + 1)) (wgt K Q (2 * (c' + 1 + d + t + 1)) (2 * (c' + 1)))
        = K.mul (cN K 2) (wgt K Q (2 * (c' + 1 + d + t + 1)) (2 * (c' + 1))) from mulS_two K (2 * c' + 1) _,
      mulS_two K (2 * (c' + 1)) _]

/-- one diagonal c ≤ p: the matched groups t < N plus the unmatched positive term t = N -/
theorem term_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p r c : Nat) (hc : c ≤ p) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (r + 1 + 1 + (p - c))))))
      (K.neg (K.mul (cN K (2 * p + 1))
        (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (r + 1 + (p - c))))))) := by
  rw [show r + 1 + 1 + (p - c) = r + 1 + (p - c) + 1 by lib_nat]
  generalize r + 1 + (p - c) = N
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

/-- **6f-A′-2d (even n = 2p)**: for 0 ≤ Q, 10Q ≤ 7 and every length L = 2p + 2 + r′,
    (2p+1)·4q²C_{2p+1}(L) ≤ (2p+2) Q^{4p+3}·4q²C_{2p}(L) -/
theorem lr_even_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h7 : O.le (K.mul (cN K 10) Q) (cN K 7)) (p r : Nat) :
    O.le (K.mul (cN K (2 * p + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q (2 * p + 1 + (r + 1))) (hl K Q (2 * p + 1 + (r + 1))) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q (2 * p + 1 + (r + 1))) (hl K Q (2 * p + 1 + (r + 1))) (2 * p)) (pwR K (K.mul Q Q) 2))))) := by
  have ho := HeatAsmO.cgc_odd K Q p r
  rw [show 2 * (p + 1) + r = 2 * p + 1 + (r + 1) by lib_nat] at ho
  rw [HeatAsm.cgc_even K Q p (r + 1), ho]
  apply ThetaLow.le_of_sub K O
  rw [← lin3 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (cN K (2 * p + 1))]
  exact sumN_nn_lt K O _ (p + 1) (fun c hc => term_nn K O h1 h10 Q hQ0 h7 p r c (Nat.le_of_lt_succ hc))

end HeatLRPair

#print axioms HeatLRPair.sumN_nn_lt
#print axioms HeatLRPair.lin3
#print axioms HeatLRPair.mulS_add
#print axioms HeatLRPair.mulS_sum
#print axioms HeatLRPair.mulS_nn
#print axioms HeatLRPair.mulS_two
#print axioms HeatLRPair.wgt_nn
#print axioms HeatLRPair.gE_nn
#print axioms HeatLRPair.term_nn
#print axioms HeatLRPair.lr_even_small
