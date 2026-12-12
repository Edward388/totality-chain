/-
  ym/PairNMid — T45, G78m 6f-A′-2c-i (odd n, middle x): for odd n = 2k + 1 every σ-grouped pair is ≥ 0 when
  5x ≤ 4 (x ≤ 0.8), uniformly in k — the head pair (m = 0) alone, the inner twins with gap ≥ 9 via 5x⁵ ≤ 2,
  and the pairs m ≥ 1 by the tail bound (PairN.pairO_tail).
    domM15     5x ≤ 4, 3x⁵ ≤ 1, 12B1 + 5B2 ≤ 15A ⇒ 0 ≤ tm15 A B1 B2 e d x
    natOM      the m = 0 head coefficients (core 12(c+1)² + 10c(c+2) ≤ 15(2c+1)(c+1), c = k + 1)
    mid_facts  5x ≤ 4 ⇒ x ≤ 1, 3x⁵ ≤ 1, 5x⁵ ≤ 2
    pairO_mid  0 ≤ x, 5x ≤ 4 ⇒ 0 ≤ pairO k m x (all k, m)
  Lean 4 core only, no axioms.
-/
import ym.PairN
import ym.SmallQ

namespace PairNMid

open YMChain LinkIntegral SU2Char PairN

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem natOM (k : Nat) :
    12 * ((2 * k + 2) * (4 * (k + 0 + 1 + 1) * (k + 0 + 1 + 1))) + 5 * ((2 * k + 2) * (8 * (k + 0 + 1) * (k + 0 + 1 + 2)))
      ≤ 15 * ((2 * k + 3) * (8 * (k + 0 + 1) * (k + 0 + 1 + 1))) := by
  rw [show 2 * k + 2 = 2 * (k + 0 + 1) by lib_nat, show 2 * k + 3 = 2 * (k + 0 + 1) + 1 by lib_nat]
  generalize k + 0 + 1 = c
  have core : 12 * ((c + 1) * (c + 1)) + 10 * (c * (c + 2)) ≤ 15 * ((2 * c + 1) * (c + 1)) := by lib_nat_le
  have t := Nat.mul_le_mul_left (8 * c) core
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))

theorem domM15 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hx : O.le (K.mul (cN K 5) x) (cN K 4)) (h5 : O.le (K.mul (cN K 3) (pwR K x 5)) K.one)
    (A B1 B2 e d : Nat) (hN : 12 * B1 + 5 * B2 ≤ 15 * A) :
    O.le K.zero (tm15 K A B1 B2 e d x) := by
  unfold tm15
  apply AltSum.le_sub K O
  have p5 := ThetaDup5.pw_nn K O x hx0 h1 5
  have pe := ThetaDup5.pw_nn K O x hx0 h1 e
  have pd1 := HeatClass.pw_le_one K O x hx0 hx1 d
  have c1 := SU2CharExp.cN_nn K O h1 B1
  have c2 := SU2CharExp.cN_nn K O h1 B2
  have c3 := SU2CharExp.cN_nn K O h1 3
  have c5 := SU2CharExp.cN_nn K O h1 5
  have q1 : O.le (K.mul (pwR K x d) x) x := by
    have := O.mul_le_mul_right _ _ _ pd1 hx0
    rw [K.one_mul] at this
    exact this
  have q5 : O.le (K.mul (pwR K x d) (pwR K x 5)) (pwR K x 5) := by
    have := O.mul_le_mul_right _ _ _ pd1 p5
    rw [K.one_mul] at this
    exact this
  have bq := O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ c1 q1) (N0CellC.mul_le_l K O _ _ _ c2 q5)
  have c15 := N0CellD.one_le_cN K O h1 15 (by decide)
  have bA : O.le (K.add (K.mul (cN K B1) x) (K.mul (cN K B2) (pwR K x 5))) (cN K A) := by
    apply O.pos_cancel _ _ (cN K 15) (O.le_trans _ _ _ h1 c15) (N0CellD.ne_of_one_le K O h1 h10 _ c15)
    have s1 := O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ (O.mul_nonneg _ _ c3 c1) hx)
      (N0CellC.mul_le_l K O _ _ _ (O.mul_nonneg _ _ c5 c2) h5)
    have s2 := SU2CharExp.cN_mono K O h1 _ _ hN
    rw [SU2Char.cN_add K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K] at s2
    rw [show cN K 12 = K.mul (cN K 3) (cN K 4) from SU2CharExp.cN_mul K 3 4,
      show cN K 15 = K.mul (cN K 3) (cN K 5) from SU2CharExp.cN_mul K 3 5] at s2
    rw [show cN K 15 = K.mul (cN K 3) (cN K 5) from SU2CharExp.cN_mul K 3 5]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 3 = u3; generalize cN K 5 = u5
      generalize pwR K x 5 = p; lib_ring
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 3 = u3; generalize cN K 4 = u4
      generalize cN K 5 = u5; lib_ring
    · generalize cN K A = a; generalize cN K 3 = u3; generalize cN K 5 = u5; lib_ring
  have all := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ bq bA) pe
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) all
  have e1 : pwR K x 1 = x := K.one_mul x
  rw [GKS.pwR_add K x e (d + 1), GKS.pwR_add K x e (d + 5), GKS.pwR_add K x d 1, GKS.pwR_add K x d 5, e1]
  generalize cN K B1 = b1; generalize cN K B2 = b2; generalize pwR K x e = u; generalize pwR K x d = v
  generalize pwR K x 5 = w; lib_ring

/-- 5x ≤ 4 gives x ≤ 1, 3x⁵ ≤ 1, 5x⁵ ≤ 2 -/
theorem mid_facts (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h4 : O.le (K.mul (cN K 5) x) (cN K 4)) :
    O.le x K.one ∧ O.le (K.mul (cN K 3) (pwR K x 5)) K.one ∧ O.le (K.mul (cN K 5) (pwR K x 5)) (cN K 2) := by
  have c5 := N0CellD.one_le_cN K O h1 5 (by decide)
  have hx1 : O.le x K.one := by
    apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ h4
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 4 5 (by decide)) (N0Close.le_eq K O _ _ (K.one_mul _).symm)))
  have y0 : O.le K.zero (K.mul (cN K 5) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 5) hx0
  have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h4 5
  rw [GKS2.pwR_mul K, pw5_cN K, pw5_cN K] at pm
  refine ⟨hx1, ?_, ?_⟩
  · have c1042 := N0CellD.one_le_cN K O h1 1042 (by decide)
    apply O.pos_cancel _ _ (cN K 1042) (O.le_trans _ _ _ h1 c1042) (N0CellD.ne_of_one_le K O h1 h10 _ c1042)
    have p1 := HeatClass.pw_le_one K O x hx0 hx1 5
    have s := O.add_le_add _ _ _ _ pm p1
    have e : K.mul (cN K 3) (cN K 1042) = K.add (cN K (5 * 5 * 5 * 5 * 5)) K.one := by
      rw [← SU2CharExp.cN_mul K 3 1042, show (3 * 1042 : Nat) = 5 * 5 * 5 * 5 * 5 + 1 from rfl, SU2Char.cN_add K,
        SU2CharExp.cN_one K]
    have e2 : K.add (cN K (4 * 4 * 4 * 4 * 4)) K.one = cN K 1025 := by
      rw [show (1025 : Nat) = 4 * 4 * 4 * 4 * 4 + 1 from rfl, SU2Char.cN_add K, SU2CharExp.cN_one K]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ e2) (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 1025 1042 (by decide))
        (N0Close.le_eq K O _ _ (K.one_mul _).symm))))
    have e3 : K.mul (K.mul (cN K 3) (pwR K x 5)) (cN K 1042) = K.mul (K.mul (cN K 3) (cN K 1042)) (pwR K x 5) := by
      generalize cN K 3 = a; generalize cN K 1042 = b; generalize pwR K x 5 = p; lib_ring
    rw [e3, e]
    generalize cN K (5 * 5 * 5 * 5 * 5) = a; generalize pwR K x 5 = p; lib_ring
  · have c625 := N0CellD.one_le_cN K O h1 625 (by decide)
    apply O.pos_cancel _ _ (cN K 625) (O.le_trans _ _ _ h1 c625) (N0CellD.ne_of_one_le K O h1 h10 _ c625)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pm
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (4 * 4 * 4 * 4 * 4) 1250 (by decide)) (N0Close.le_eq K O _ _ ?_)))
    · rw [show cN K (5 * 5 * 5 * 5 * 5) = K.mul (cN K 5) (cN K 625) from SU2CharExp.cN_mul K 5 625]
      generalize cN K 5 = a; generalize cN K 625 = b; generalize pwR K x 5 = p; lib_ring
    · exact SU2CharExp.cN_mul K 2 625

/-- **6f-A′-2c-i (odd n = 2k + 1)**: 0 ≤ x, 5x ≤ 4 ⇒ every σ-grouped pair is ≥ 0 -/
theorem pairO_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h4 : O.le (K.mul (cN K 5) x) (cN K 4)) (k m : Nat) : O.le K.zero (pairO K k m x) := by
  have f := mid_facts K O h1 h10 x hx0 h4
  cases m with
  | zero =>
    unfold pairO
    have hh : O.le K.zero (headO K k 0 x) := by
      unfold headO
      exact domM15 K O h1 h10 x hx0 f.1 h4 f.2.1 _ _ _ _ _ (natOM k)
    have hf : ∀ p, O.le K.zero (funO K 0 x p) := fun p => by
      unfold funO
      exact domT K O h1 h10 x hx0 f.1 _ _ _ _ 5 (4 * (p.1 + 1)) (by lib_nat) f.2.2
        (natFO (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + 0 + 1) (p.2 + 1 + 0))
    have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ hf (pts k))
    rw [K.zero_add] at this
    exact this
  | succ m' =>
    apply pairO_tail K O h1 h10 x hx0 f.1 k (m' + 1)
    have hp : O.le (pwR K x (4 * (m' + 1) + 1)) (pwR K x 5) := by
      rw [show 4 * (m' + 1) + 1 = 5 + 4 * m' by lib_nat]
      exact SmallQ.pw_anti K O h1 x hx0 f.1 _ _
    exact O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) hp) f.2.2

end PairNMid

#print axioms PairNMid.natOM
#print axioms PairNMid.domM15
#print axioms PairNMid.mid_facts
#print axioms PairNMid.pairO_mid
