/-
  ym/DiagBase — T45, G78m 6f-A′-2f: the first all-diagonal box step is ≤ 0 (20Q ≤ 19), hence every later one.
    W            (4c+16) Q^{4c+21} ≤ 2c + 7                         (from DiagStep.J)
    term_le      2A·FF(2e+2) ≤ B·FF(2e+1) for p = c + 3 ≥ 3, every e  (Q^{8e+6} and (4e+4) ≤ 2(4e+2))
    td_nonpos, top_nonpos, sum_nonpos, base_big    DS (c+2) 1 ≤ 0 term by term
    base0        p = 1:  DS 0 1 = 32Q³⁹ − 36Q¹⁸ + 32Q¹⁵ − 12Q² = −Q²[2S + 6(1 − Q³⁷) + Q¹⁶(10 − 26Q²¹)],
                 S = 8Q¹⁰(1−Q³)² + 4Q⁴(1−Q⁶)² + 2(1−Q⁴)² + (1−Q⁸)²  (the AM–GM chain 16Q¹³ ≤ 3 + 13Q¹⁶)
    base1        p = 2:  −DS 1 1 = Q⁵⁰(28 + 72(1−Q³³)) + 20Q²(1−Q¹⁷) + 28Q¹⁸(1−Q) + Q¹⁸(32 − 96Q²⁵)
    ds_base      DS q 1 ≤ 0 for every q
    ds_all       DS q (1 + m) ≤ 0 for every q, m   (with DiagSum.ds_stay)
  Lean 4 core only, no axioms.
-/
import ym.DiagSum
import ym.N0BandM

namespace DiagBase

open YMChain LinkIntegral SU2Char DiagStep DiagSum

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) :=
  O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ ha hb)

theorem neg_np (a : R) (ha : O.le K.zero a) : O.le (K.neg a) K.zero :=
  O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _
    (O.add_le_add _ _ _ _ ha (O.le_refl (K.neg a))) (N0Close.le_eq K O _ _ (by lib_ring)))

theorem sub_np (a b : R) (h : O.le a b) : O.le (K.add a (K.neg b)) K.zero :=
  O.le_trans _ _ _ (O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))) (N0Close.le_eq K O _ _ (by lib_ring))

theorem W (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c : Nat) :
    O.le (K.mul (cN K (4 * c + 16)) (pwR K Q (4 * c + 21))) (cN K (2 * c + 7)) := by
  have c5 := N0CellD.one_le_cN K O h1 (2 * c + 5) (by lib_nat_le)
  apply O.pos_cancel _ _ (cN K (2 * c + 5)) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
  have a := O.mul_le_mul_right _ _ (pwR K Q (4 * c + 21))
    (SU2CharExp.cN_mono K O h1 ((4 * c + 16) * (2 * c + 5)) (4 * (c + 3) * (2 * c + 7)) (by lib_nat_le))
    (AreaLower.pw_nn K O Q hQ0 h1 _)
  have b := N0CellC.mul_le_l K O _ _ (cN K (2 * c + 7)) (SU2CharExp.cN_nn K O h1 _) (J K O h1 h10 Q hQ0 hQ1 h19 c)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) b))
  · rw [cN_split K (4 * c + 16) (2 * c + 5) _ rfl]
    generalize cN K (4 * c + 16) = x; generalize cN K (2 * c + 5) = y; generalize pwR K Q (4 * c + 21) = z; lib_ring
  · rw [cN_split K (4 * (c + 3)) (2 * c + 7) (4 * (c + 3) * (2 * c + 7)) rfl]
    generalize cN K (4 * (c + 3)) = x; generalize cN K (2 * c + 7) = y; generalize pwR K Q (4 * c + 21) = z; lib_ring

theorem term_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c e : Nat) :
    O.le (K.mul (Mp K Q (c + 3)) (FF K Q (2 * e + 1 + 1))) (K.mul (Bp K (c + 3)) (FF K Q (2 * e + 1))) := by
  have core : O.le (K.mul (K.mul (cN K (4 * c + 16)) (pwR K Q (4 * c + 21))) (K.mul (cN K (4 * e + 4)) (pwR K Q (8 * e))))
      (cN K (2 * (2 * c + 7) * (4 * e + 2))) := by
    have a := O.mul_le_mul_right _ _ (K.mul (cN K (4 * e + 4)) (pwR K Q (8 * e))) (W K O h1 h10 Q hQ0 hQ1 h19 c)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
    have b := N0CellC.mul_le_l K O _ _ (K.mul (cN K (2 * c + 7)) (cN K (4 * e + 4)))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)) (Tail.pw_le_one K O h1 Q hQ0 hQ1 (8 * e))
    refine O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (SU2CharExp.cN_mono K O h1 ((2 * c + 7) * (4 * e + 4))
        (2 * (2 * c + 7) * (4 * e + 2)) (by lib_nat_le)))))
    · generalize cN K (2 * c + 7) = x; generalize cN K (4 * e + 4) = y; generalize pwR K Q (8 * e) = z; lib_ring
    · rw [cN_split K (2 * c + 7) (4 * e + 4) _ rfl]
      generalize cN K (2 * c + 7) = x; generalize cN K (4 * e + 4) = y; lib_ring
  have G0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * (2 * e + 1) * (2 * e + 1))
  have m := O.mul_le_mul_right _ _ _ core G0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold Mp FF
    rw [pw_split K Q (8 * e + 6) (2 * (2 * e + 1) * (2 * e + 1)) (2 * (2 * e + 1 + 1) * (2 * e + 1 + 1)) (by lib_nat),
      pw_split K Q 6 (8 * e) (8 * e + 6) (by lib_nat),
      pw_split K Q (4 * (c + 3) + 3) 6 (4 * c + 21) (by lib_nat),
      cN_split K 2 (2 * (c + 3) + 2) (4 * c + 16) (by lib_nat),
      show 4 * e + 4 = 2 * (2 * e + 1 + 1) by lib_nat]
    generalize cN K 2 = x1; generalize cN K (2 * (c + 3) + 2) = x2; generalize cN K (2 * (2 * e + 1 + 1)) = x3
    generalize pwR K Q (4 * (c + 3) + 3) = y1; generalize pwR K Q 6 = y2; generalize pwR K Q (8 * e) = y3
    generalize pwR K Q (2 * (2 * e + 1) * (2 * e + 1)) = y4; lib_ring
  · unfold Bp FF
    rw [cN_split K (2 * (2 * (c + 3) + 1)) (2 * (2 * e + 1)) (2 * (2 * c + 7) * (4 * e + 2)) (by lib_nat)]
    generalize cN K (2 * (2 * (c + 3) + 1)) = x1; generalize cN K (2 * (2 * e + 1)) = x2
    generalize pwR K Q (2 * (2 * e + 1) * (2 * e + 1)) = y; lib_ring

theorem td_nonpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c e : Nat) :
    O.le (Td K Q (Mp K Q (c + 3)) (Bp K (c + 3)) (2 * e + 1)) K.zero :=
  sub_np K O _ _ (term_le K O h1 h10 Q hQ0 hQ1 h19 c e)

theorem top_nonpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c : Nat) :
    O.le (Td K Q (Ap K Q (c + 3)) (Bp K (c + 3)) (2 * (c + 3) + 1)) K.zero := by
  have t := term_le K O h1 h10 Q hQ0 hQ1 h19 c (c + 3)
  have x0 : O.le K.zero (K.mul (Ap K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
      (ff_nn K O h1 Q hQ0 _)
  have d := O.add_le_add _ _ _ _ (O.le_refl (K.mul (Ap K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1)))) x0
  have le2 : O.le (K.mul (Ap K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1)))
      (K.mul (Mp K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ d (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · show K.add (K.mul (Ap K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1))) (K.mul (Ap K Q (c + 3)) (FF K Q (2 * (c + 3) + 1 + 1)))
        = K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (Ap K Q (c + 3))) (FF K Q (2 * (c + 3) + 1 + 1))
      generalize Ap K Q (c + 3) = a; generalize FF K Q (2 * (c + 3) + 1 + 1) = f; lib_ring
  exact sub_np K O _ _ (O.le_trans _ _ _ le2 t)

theorem sum_nonpos (f : Nat → R) (h : ∀ e, O.le (f e) K.zero) : ∀ n, O.le (QBinom.sumN K f n) K.zero
  | 0 => O.le_refl _
  | n + 1 => O.le_trans _ _ _ (O.add_le_add _ _ _ _ (sum_nonpos f h n) (h n)) (N0Close.le_eq K O _ _ (by lib_ring))

theorem base_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c : Nat) : O.le (DS K Q (c + 2) 1) K.zero := by
  have a := top_nonpos K O h1 h10 Q hQ0 hQ1 h19 c
  have b := sum_nonpos K O (fun e => Td K Q (Mp K Q (c + 3)) (Bp K (c + 3)) (2 * e + 1))
    (fun e => td_nonpos K O h1 h10 Q hQ0 hQ1 h19 c e) (c + 3)
  exact O.le_trans _ _ _ (O.add_le_add _ _ _ _ a b) (N0Close.le_eq K O _ _ (by lib_ring))

/-- p = 1 -/
theorem base0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : O.le (DS K Q 0 1) K.zero := by
  have sq := fun a : R => SecondRingStep.sq_nn K O a
  have om := fun k => AltSum.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ0 hQ1 k)
  have pw := fun k => AreaLower.pw_nn K O Q hQ0 h1 k
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have S0 : O.le K.zero (K.add (K.add (K.add
      (K.mul (K.mul (cN K 8) (pwR K Q 10)) (K.mul (K.add K.one (K.neg (pwR K Q 3))) (K.add K.one (K.neg (pwR K Q 3)))))
      (K.mul (K.mul (cN K 4) (pwR K Q 4)) (K.mul (K.add K.one (K.neg (pwR K Q 6))) (K.add K.one (K.neg (pwR K Q 6))))))
      (K.mul (cN K 2) (K.mul (K.add K.one (K.neg (pwR K Q 4))) (K.add K.one (K.neg (pwR K Q 4))))))
      (K.mul (K.add K.one (K.neg (pwR K Q 8))) (K.add K.one (K.neg (pwR K Q 8))))) :=
    nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 8) (pw 10)) (sq _))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 4) (pw 4)) (sq _)))
      (O.mul_nonneg _ _ (cn 2) (sq _))) (sq _)
  have T0 := AltSum.le_sub K O _ _ (pq K O h1 h10 Q hQ0 h19 21 26 10 (by decide) (by decide))
  have E0 := O.mul_nonneg _ _ (pw 2) (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (cn 2) S0)
    (O.mul_nonneg _ _ (cn 6) (om 37))) (O.mul_nonneg _ _ (pw 16) T0))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (neg_np K O _ E0)
  show K.add
      (K.add (K.mul (K.mul (cN K 4) (pwR K Q 7)) (K.mul (cN K 8) (pwR K Q 32)))
        (K.neg (K.mul (cN K 6) (K.mul (cN K 6) (pwR K Q 18)))))
      (K.add K.zero (K.add (K.mul (K.mul (cN K 2) (K.mul (cN K 4) (pwR K Q 7))) (K.mul (cN K 4) (pwR K Q 8)))
        (K.neg (K.mul (cN K 6) (K.mul (cN K 2) (pwR K Q 2)))))) = _
  rw [N0BandM.pwR_pw K Q 7, N0BandM.pwR_pw K Q 32, N0BandM.pwR_pw K Q 18, N0BandM.pwR_pw K Q 8,
    N0BandM.pwR_pw K Q 2, N0BandM.pwR_pw K Q 10, N0BandM.pwR_pw K Q 3, N0BandM.pwR_pw K Q 4, N0BandM.pwR_pw K Q 6,
    N0BandM.pwR_pw K Q 37, N0BandM.pwR_pw K Q 16, N0BandM.pwR_pw K Q 21]
  unfold SU2Char.cN
  lib_ring

/-- p = 2 -/
theorem base1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : O.le (DS K Q 1 1) K.zero := by
  have om := fun k => AltSum.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ0 hQ1 k)
  have pw := fun k => AreaLower.pw_nn K O Q hQ0 h1 k
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have T1 := AltSum.le_sub K O _ _ (pq K O h1 h10 Q hQ0 h19 25 96 32 (by decide) (by decide))
  have E1 := nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _
    (O.mul_nonneg _ _ (pw 50) (nn_add K O _ _ (cn 28) (O.mul_nonneg _ _ (cn 72) (om 33))))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 20) (pw 2)) (om 17)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 28) (pw 18)) (AltSum.le_sub K O _ _ hQ1)))
    (O.mul_nonneg _ _ (pw 18) T1)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (neg_np K O _ E1)
  show K.add
      (K.add (K.mul (K.mul (cN K 6) (pwR K Q 11)) (K.mul (cN K 12) (pwR K Q 72)))
        (K.neg (K.mul (cN K 10) (K.mul (cN K 10) (pwR K Q 50)))))
      (K.add (K.add K.zero
          (K.add (K.mul (K.mul (cN K 2) (K.mul (cN K 6) (pwR K Q 11))) (K.mul (cN K 4) (pwR K Q 8)))
            (K.neg (K.mul (cN K 10) (K.mul (cN K 2) (pwR K Q 2))))))
        (K.add (K.mul (K.mul (cN K 2) (K.mul (cN K 6) (pwR K Q 11))) (K.mul (cN K 8) (pwR K Q 32)))
          (K.neg (K.mul (cN K 10) (K.mul (cN K 6) (pwR K Q 18)))))) = _
  rw [N0BandM.pwR_pw K Q 11, N0BandM.pwR_pw K Q 72, N0BandM.pwR_pw K Q 50, N0BandM.pwR_pw K Q 8,
    N0BandM.pwR_pw K Q 2, N0BandM.pwR_pw K Q 32, N0BandM.pwR_pw K Q 18, N0BandM.pwR_pw K Q 33,
    N0BandM.pwR_pw K Q 17, N0BandM.pwR_pw K Q 25]
  unfold SU2Char.cN
  lib_ring

theorem ds_base (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : ∀ q, O.le (DS K Q q 1) K.zero
  | 0 => base0 K O h1 h10 Q hQ0 hQ1 h19
  | 1 => base1 K O h1 h10 Q hQ0 hQ1 h19
  | c + 2 => base_big K O h1 h10 Q hQ0 hQ1 h19 c

/-- **every all-diagonal box step is ≤ 0** (n = 2p ≥ 2, 0 < Q, 20Q ≤ 19) -/
theorem ds_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q m : Nat) :
    O.le (DS K Q q (0 + 1 + m)) K.zero :=
  ds_stay K O h1 h10 Q hQ0 hQne hQ1 h19 q 0 (ds_base K O h1 h10 Q hQ0 hQ1 h19 q) m

end DiagBase

#print axioms DiagBase.nn_add
#print axioms DiagBase.neg_np
#print axioms DiagBase.sub_np
#print axioms DiagBase.W
#print axioms DiagBase.term_le
#print axioms DiagBase.td_nonpos
#print axioms DiagBase.top_nonpos
#print axioms DiagBase.sum_nonpos
#print axioms DiagBase.base_big
#print axioms DiagBase.base0
#print axioms DiagBase.base1
#print axioms DiagBase.ds_base
#print axioms DiagBase.ds_all
