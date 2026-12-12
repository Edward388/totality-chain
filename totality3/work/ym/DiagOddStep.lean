/-
  ym/DiagOddStep — T45, G78m 6f-A′-2f, odd n = 2p + 1: the per-diagonal step comparison of DiagStep with the odd
  constants M = 2(2p+3)Q^{4p+5}, B = 2(2p+2) (ratio (n+2)Q^{2n+3}/(n+1) at n = 2p + 1).  Every odd diagonal c ≤ p
  has offset N − k = 2c + 2, the crossC shape, and p ≥ c, so the reduction goes to p = c:
    Jo c : (2c+5) Q^{4c+19} ≤ c + 2                                  (c = 0: 5Q¹⁹ ≤ 2; induction)
    Ho c : 2(2c+3)(2c+1) Q^{4c+15} ≤ (2c+2)(2c+1 + Q^{8c+4})        (c = 0 from 3Q¹¹ ≤ 2)
    SCo, CIo, RIo     the scalar bound, the p = c form and every p ≥ c (as SC, CI, RI with k1 = (2c+3)Q^{4c+5},
                      k2 = 2c + 2)
    crossCo           FF N · Td(w+2) ≤ FF(N+1) · Td(w+1),  N = w + 2c + 3,  M = Modd(c+d), B = Bodd(c+d)
  for 0 ≤ Q, 20Q ≤ 19.  Lean 4 core only, no axioms.
-/
import ym.DiagStep

namespace DiagOdd

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem Jo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    ∀ c, O.le (K.mul (cN K (2 * c + 5)) (pwR K Q (4 * c + 19))) (cN K (c + 2))
  | 0 => pq K O h1 h10 Q hQ0 h19 19 5 2 (by decide) (by decide)
  | c + 1 => by
    have ih := Jo h1 h10 Q hQ0 hQ1 h19 c
    have cpos := N0CellD.one_le_cN K O h1 (2 * c + 5) (by lib_nat_le)
    apply O.pos_cancel _ _ (cN K (2 * c + 5)) (O.le_trans _ _ _ h1 cpos) (N0CellD.ne_of_one_le K O h1 h10 _ cpos)
    have e1 : K.mul (K.mul (cN K (2 * (c + 1) + 5)) (pwR K Q (4 * (c + 1) + 19))) (cN K (2 * c + 5))
        = K.mul (K.mul (cN K (2 * c + 5)) (pwR K Q (4 * c + 19))) (K.mul (cN K (2 * c + 7)) (pwR K Q 4)) := by
      rw [pw_split K Q (4 * c + 19) 4 (4 * (c + 1) + 19) (by lib_nat), show 2 * (c + 1) + 5 = 2 * c + 7 by lib_nat]
      generalize cN K (2 * c + 5) = x; generalize cN K (2 * c + 7) = y
      generalize pwR K Q (4 * c + 19) = z; generalize pwR K Q 4 = u; lib_ring
    have q4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
    have t1 : O.le (K.mul (cN K (2 * c + 7)) (pwR K Q 4)) (cN K (2 * c + 7)) :=
      O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _) q4)
        (N0Close.le_eq K O _ _ (by generalize cN K (2 * c + 7) = x; lib_ring))
    have s1 := O.mul_le_mul_right _ _ (K.mul (cN K (2 * c + 7)) (pwR K Q 4)) ih
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 4))
    have s2 := N0CellC.mul_le_l K O _ _ (cN K (c + 2)) (SU2CharExp.cN_nn K O h1 _) t1
    rw [e1]
    refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K (c + 2) (2 * c + 7)).symm)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ ((c + 1 + 2) * (2 * c + 5)) (by lib_nat_le))
        (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K _ _)))))

theorem Ho (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c : Nat) :
    O.le (K.mul (cN K (2 * (2 * c + 3) * (2 * c + 1))) (pwR K Q (4 * c + 15)))
      (K.mul (cN K (2 * c + 2)) (K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)))) := by
  have q4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have q4n := AreaLower.pw_nn K O Q hQ0 h1 4
  cases c with
  | zero =>
    show O.le (K.mul (cN K 6) (pwR K Q 15)) (K.mul (cN K 2) (K.add (cN K 1) (pwR K Q 4)))
    have n11 := pq K O h1 h10 Q hQ0 h19 11 3 2 (by decide) (by decide)
    have a := N0CellC.mul_le_l K O _ _ (K.mul (cN K 2) (pwR K Q 4))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) q4n) n11
    have b := N0CellC.mul_le_l K O _ _ (cN K 2) (SU2CharExp.cN_nn K O h1 2) q4
    have b2 := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 2) (pwR K Q 4))) b
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b2 (N0Close.le_eq K O _ _ ?_))))
    · rw [pw_split K Q 4 11 15 rfl, cN_split K 2 3 6 rfl]
      generalize cN K 2 = x; generalize cN K 3 = y; generalize pwR K Q 4 = u; generalize pwR K Q 11 = v; lib_ring
    · rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
      generalize pwR K Q 4 = u; lib_ring
    · rw [SU2CharExp.cN_one K]
      generalize cN K 2 = x; generalize pwR K Q 4 = u; lib_ring
  | succ c =>
    have j := Jo K O h1 h10 Q hQ0 hQ1 h19 c
    have a := N0CellC.mul_le_l K O _ _ (cN K (2 * (2 * c + 3))) (SU2CharExp.cN_nn K O h1 _) j
    have u0 := AreaLower.pw_nn K O Q hQ0 h1 (8 * (c + 1) + 4)
    have t : O.le (K.mul (cN K (2 * (c + 1) + 2)) (cN K (2 * (c + 1) + 1)))
        (K.mul (cN K (2 * (c + 1) + 2)) (K.add (cN K (2 * (c + 1) + 1)) (pwR K Q (8 * (c + 1) + 4)))) := by
      have x := O.add_le_add _ _ _ _ (O.le_refl (cN K (2 * (c + 1) + 1))) u0
      exact N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _)
        (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by generalize cN K (2 * (c + 1) + 1) = y; lib_ring)) x)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K (2 * (2 * c + 3)) (c + 2)).symm)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ ((2 * (c + 1) + 2) * (2 * (c + 1) + 1)) (by lib_nat_le))
        (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K _ _)) t))))
    rw [show 4 * (c + 1) + 15 = 4 * c + 19 by lib_nat,
      cN_split K (2 * (2 * c + 3)) (2 * c + 5) (2 * (2 * (c + 1) + 3) * (2 * (c + 1) + 1)) (by lib_nat)]
    generalize cN K (2 * (2 * c + 3)) = x; generalize cN K (2 * c + 5) = y; generalize pwR K Q (4 * c + 19) = z
    lib_ring

/-- the scalar bound (all w): (2c+3) Q^{4c+5} Q^{4w+10} (2w+4)(2c+1) ≤ (2c+2)(2w+2)(2c+1 + Q^{8c+4}) -/
theorem SCo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w : Nat) :
    O.le (K.mul (K.mul (K.mul (K.mul (cN K (2 * c + 3)) (pwR K Q (4 * c + 5))) (pwR K Q (4 * w + 10)))
        (cN K (2 * w + 4))) (cN K (2 * c + 1)))
      (K.mul (K.mul (cN K (2 * c + 2)) (cN K (2 * w + 2))) (K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)))) := by
  have r1 : O.le (K.mul (cN K (2 * w + 4)) (pwR K Q (4 + 4 * w))) (K.mul (cN K (4 * w + 4)) (pwR K Q 4)) := by
    have x1 := N0CellC.mul_le_l K O _ _ (cN K (2 * w + 4)) (SU2CharExp.cN_nn K O h1 _)
      (SmallQ.pw_anti K O h1 Q hQ0 hQ1 4 (4 * w))
    exact O.le_trans _ _ _ x1 (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (by lib_nat_le))
      (AreaLower.pw_nn K O Q hQ0 h1 4))
  have hh := Ho K O h1 h10 Q hQ0 hQ1 h19 c
  have pre := N0CellC.mul_le_l K O _ _ (K.mul (K.mul (cN K (2 * c + 3)) (cN K (2 * c + 1))) (pwR K Q (4 * c + 11)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
      (AreaLower.pw_nn K O Q hQ0 h1 _)) r1
  have post := N0CellC.mul_le_l K O _ _ (cN K (2 * w + 2)) (SU2CharExp.cN_nn K O h1 _) hh
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pre (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ post (N0Close.le_eq K O _ _ ?_))))
  · rw [pw_split K Q (4 * c + 1) 4 (4 * c + 5) (by lib_nat), pw_split K Q (4 + 4 * w) 6 (4 * w + 10) (by lib_nat),
      pw_split K Q (4 * c + 1) 10 (4 * c + 11) (by lib_nat), pw_split K Q 4 6 10 rfl]
    generalize cN K (2 * c + 3) = x1; generalize cN K (2 * c + 1) = x2; generalize cN K (2 * w + 4) = x3
    generalize pwR K Q (4 * c + 1) = y1; generalize pwR K Q 4 = y2; generalize pwR K Q 6 = y3
    generalize pwR K Q (4 + 4 * w) = y4; lib_ring
  · rw [cN_split K 2 (2 * w + 2) (4 * w + 4) (by lib_nat),
      cN_split K 2 ((2 * c + 3) * (2 * c + 1)) (2 * (2 * c + 3) * (2 * c + 1)) (by lib_nat),
      cN_split K (2 * c + 3) (2 * c + 1) _ rfl, pw_split K Q (4 * c + 11) 4 (4 * c + 15) (by lib_nat)]
    generalize cN K (2 * c + 3) = x1; generalize cN K (2 * c + 1) = x2; generalize cN K (2 * w + 2) = x3
    generalize cN K 2 = x4; generalize pwR K Q (4 * c + 11) = y1; generalize pwR K Q 4 = y2; lib_ring
  · generalize cN K (2 * c + 2) = x1; generalize cN K (2 * w + 2) = x2
    generalize K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)) = y; lib_ring

theorem CIo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w : Nat) :
    O.le (K.mul (K.mul (cN K (2 * c + 3)) (pwR K Q (4 * c + 5))) (K.add (Dp K Q c w) (K.neg (Dm K Q c w))))
      (K.mul (cN K (2 * c + 2)) (K.add (Yp K c w) (K.neg (Ym K Q c w)))) := by
  have hq4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have om0 := AltSum.le_sub K O _ _ hq4
  have sb := sig_bd K O h1 Q hQ0 hQ1 (2 * c + 1)
  have hg := geo K Q (2 * c + 1)
  rw [show 4 * (2 * c + 1) = 8 * c + 4 by lib_nat] at hg
  have U0 := AreaLower.pw_nn K O Q hQ0 h1 (8 * c + 4)
  -- part A: the constant terms
  have pA : O.le (K.mul (K.mul (K.mul (cN K (2 * c + 3)) (pwR K Q (4 * c + 5))) (pwR K Q (4 * w + 10)))
      (cN K (8 * c + 4))) (K.mul (cN K (2 * c + 2)) (cN K (8 * c + 8))) := by
    have z1 := Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * c + 5)
    have z2 := Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * w + 10)
    have zz : O.le (K.mul (pwR K Q (4 * c + 5)) (pwR K Q (4 * w + 10))) K.one :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ z1 (AreaLower.pw_nn K O Q hQ0 h1 _))
        (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul _)) z2)
    have a := N0CellC.mul_le_l K O _ _ (K.mul (cN K (2 * c + 3)) (cN K (8 * c + 4)))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)) zz
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 ((2 * c + 3) * (8 * c + 4))
        ((2 * c + 2) * (8 * c + 8)) (by lib_nat_le)) (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K _ _)))))
    · generalize cN K (2 * c + 3) = x1; generalize cN K (8 * c + 4) = x2
      generalize pwR K Q (4 * c + 5) = y1; generalize pwR K Q (4 * w + 10) = y2; lib_ring
    · rw [SU2CharExp.cN_mul K (2 * c + 3) (8 * c + 4)]
      generalize cN K (2 * c + 3) = x1; generalize cN K (8 * c + 4) = x2; lib_ring
  -- part B: the terms carrying 1 − Q⁴
  have K2nn : O.le K.zero (K.mul (cN K (2 * c + 2)) (cN K (2 * w + 2))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)
  have bB := caseB K O _ _ (sig K Q (2 * c + 1)) (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)) sb.1 sb.2 U0 K2nn
    (SCo K O h1 h10 Q hQ0 hQ1 h19 c w)
  have Snn : O.le K.zero (K.mul (cN K (2 * w + 4 * c + 8)) (K.add K.one (K.neg (pwR K Q 4)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) om0
  have pB := O.mul_le_mul_right _ _ _ bB Snn
  have tot := O.add_le_add _ _ _ _ pA pB
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ tot (N0Close.le_eq K O _ _ ?_))
  · unfold Dp Dm
    rw [cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 4)) (8 * c + 4) ((2 * w + 4 * c + 6) * (2 * w + 6)) (by lib_nat),
      cN_split K (2 * w + 4 * c + 8) (2 * w + 4) _ rfl,
      pw_split K Q (4 * w + 10) (8 * c + 4) (4 * w + 8 * c + 14) (by lib_nat)]
    generalize pwR K Q (8 * c + 4) = U at hg ⊢
    generalize pwR K Q 4 = u at hg ⊢
    generalize sig K Q (2 * c + 1) = s at hg ⊢
    have hU : U = K.add K.one (K.neg (K.mul (K.add K.one (K.neg u)) s)) := by rw [hg]; lib_ring
    rw [hU]
    generalize cN K (2 * w + 4 * c + 8) = S; generalize cN K (2 * w + 4) = b4
    generalize cN K (8 * c + 4) = n1; generalize cN K (2 * c + 3) = k1; generalize pwR K Q (4 * c + 5) = Z
    generalize pwR K Q (4 * w + 10) = V; generalize cN K (2 * c + 1) = m
    lib_ring
  · unfold Yp Ym
    rw [cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 2)) (8 * c + 8) ((2 * w + 4 * c + 6) * (2 * w + 4)) (by lib_nat),
      cN_split K (2 * w + 4 * c + 8) (2 * w + 2) _ rfl,
      pw_split K Q (8 * c + 4) 4 (8 * c + 8) (by lib_nat)]
    generalize pwR K Q (8 * c + 4) = U at hg ⊢
    generalize pwR K Q 4 = u at hg ⊢
    generalize sig K Q (2 * c + 1) = s at hg ⊢
    have hU : U = K.add K.one (K.neg (K.mul (K.add K.one (K.neg u)) s)) := by rw [hg]; lib_ring
    rw [hU]
    generalize cN K (2 * w + 4 * c + 8) = S; generalize cN K (2 * w + 2) = b2
    generalize cN K (8 * c + 8) = n2; generalize cN K (2 * c + 2) = k2; generalize cN K (2 * c + 1) = m
    lib_ring

def Modd (Q : R) (p : Nat) : R := K.mul (cN K 2) (K.mul (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)))
def Bodd (p : Nat) : R := cN K (2 * (2 * p + 2))

theorem RIo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w d : Nat) :
    O.le (K.add (K.mul (Modd K Q (c + d)) (Dp K Q c w)) (K.mul (Bodd K (c + d)) (Ym K Q c w)))
      (K.add (K.mul (Modd K Q (c + d)) (Dm K Q c w)) (K.mul (Bodd K (c + d)) (Yp K c w))) := by
  have Mnn : O.le K.zero (Modd K Q (c + d)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
      (AreaLower.pw_nn K O Q hQ0 h1 _))
  have Bnn : O.le K.zero (Bodd K (c + d)) := SU2CharExp.cN_nn K O h1 _
  have hY : O.le (Ym K Q c w) (Yp K c w) := by
    unfold Ym Yp
    have a := N0CellC.mul_le_l K O _ _ (cN K ((2 * w + 4 * c + 8) * (2 * w + 2))) (SU2CharExp.cN_nn K O h1 _)
      (Tail.pw_le_one K O h1 Q hQ0 hQ1 (8 * c + 8))
    refine O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (SU2CharExp.cN_mono K O h1 ((2 * w + 4 * c + 8) * (2 * w + 2)) ((2 * w + 4 * c + 6) * (2 * w + 4)) (by lib_nat_le)))
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 2)) = x; lib_ring
  cases O.le_total (Dp K Q c w) (Dm K Q c w) with
  | inl h => exact O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ Mnn h) (N0CellC.mul_le_l K O _ _ _ Bnn hY)
  | inr h =>
    have ci := CIo K O h1 h10 Q hQ0 hQ1 h19 c w
    have dnn := AltSum.le_sub K O _ _ h
    have key : O.le (K.mul (cN K (2 * c + 2)) (Modd K Q (c + d)))
        (K.mul (Bodd K (c + d)) (K.mul (cN K (2 * c + 3)) (pwR K Q (4 * c + 5)))) := by
      have an := SmallQ.pw_anti K O h1 Q hQ0 hQ1 (4 * c + 5) (4 * d)
      rw [show 4 * c + 5 + 4 * d = 4 * (c + d) + 5 by lib_nat] at an
      have a := N0CellC.mul_le_l K O _ _ (cN K (2 * (2 * c + 2) * (2 * (c + d) + 3))) (SU2CharExp.cN_nn K O h1 _) an
      have b := O.mul_le_mul_right _ _ (pwR K Q (4 * c + 5))
        (SU2CharExp.cN_mono K O h1 (2 * (2 * c + 2) * (2 * (c + d) + 3)) (2 * (2 * (c + d) + 2) * (2 * c + 3))
          (by lib_nat_le)) (AreaLower.pw_nn K O Q hQ0 h1 _)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ b
        (N0Close.le_eq K O _ _ ?_)))
      · unfold Modd
        rw [cN_split K (2 * (2 * c + 2)) (2 * (c + d) + 3) _ rfl, cN_split K 2 (2 * c + 2) _ rfl]
        generalize cN K 2 = x1; generalize cN K (2 * c + 2) = x2; generalize cN K (2 * (c + d) + 3) = x3
        generalize pwR K Q (4 * (c + d) + 5) = y; lib_ring
      · unfold Bodd
        rw [cN_split K (2 * (2 * (c + d) + 2)) (2 * c + 3) _ rfl]
        generalize cN K (2 * (2 * (c + d) + 2)) = x1; generalize cN K (2 * c + 3) = x2
        generalize pwR K Q (4 * c + 5) = y; lib_ring
    have s1 := O.mul_le_mul_right _ _ _ key dnn
    have s2 := N0CellC.mul_le_l K O _ _ (Bodd K (c + d)) Bnn ci
    have c3 := N0CellD.one_le_cN K O h1 (2 * c + 2) (by lib_nat_le)
    have core : O.le (K.mul (Modd K Q (c + d)) (K.add (Dp K Q c w) (K.neg (Dm K Q c w))))
        (K.mul (Bodd K (c + d)) (K.add (Yp K c w) (K.neg (Ym K Q c w)))) := by
      apply O.pos_cancel _ _ (cN K (2 * c + 2)) (O.le_trans _ _ _ h1 c3) (N0CellD.ne_of_one_le K O h1 h10 _ c3)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _
        (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
      · generalize Modd K Q (c + d) = M; generalize Dp K Q c w = x; generalize Dm K Q c w = y
        generalize cN K (2 * c + 2) = k; lib_ring
      · generalize Bodd K (c + d) = B; generalize Dp K Q c w = x; generalize Dm K Q c w = y
        generalize K.mul (cN K (2 * c + 3)) (pwR K Q (4 * c + 5)) = z; lib_ring
      · generalize Bodd K (c + d) = B; generalize Yp K c w = x; generalize Ym K Q c w = y
        generalize cN K (2 * c + 2) = k; lib_ring
    have f := O.add_le_add _ _ _ _ core
      (O.le_refl (K.add (K.mul (Modd K Q (c + d)) (Dm K Q c w)) (K.mul (Bodd K (c + d)) (Ym K Q c w))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ f (N0Close.le_eq K O _ _ ?_))
    · generalize Modd K Q (c + d) = M; generalize Bodd K (c + d) = B; generalize Dp K Q c w = x
      generalize Dm K Q c w = y; generalize Ym K Q c w = z; lib_ring
    · generalize Modd K Q (c + d) = M; generalize Bodd K (c + d) = B; generalize Yp K c w = x
      generalize Dm K Q c w = y; generalize Ym K Q c w = z; lib_ring

/-- **odd diagonal c**: F(s−2)·N ≤ F(s)·T for p = c + d and 20Q ≤ 19 -/
theorem crossCo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w d N : Nat) (hN : w + 2 * c + 3 = N) :
    O.le (K.mul (FF K Q N) (Td K Q (Modd K Q (c + d)) (Bodd K (c + d)) (w + 2)))
      (K.mul (FF K Q (N + 1)) (Td K Q (Modd K Q (c + d)) (Bodd K (c + d)) (w + 1))) := by
  subst hN
  have e1 := ffmul K Q (w + 2 * c + 3) (w + 2 + 1) ((2 * w + 4 * c + 6) * (2 * w + 6))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (4 * w + 10) (by lib_nat) (by lib_nat)
  have e3 := ffmul K Q (w + 2 * c + 3) (w + 2) ((2 * w + 4 * c + 6) * (2 * w + 4))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) 0 (by lib_nat) (by lib_nat)
  have e2 := ffmul K Q (w + 2 * c + 3 + 1) (w + 1 + 1) ((2 * w + 4 * c + 8) * (2 * w + 4))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (4 * w + 8 * c + 14) (by lib_nat) (by lib_nat)
  have e4 := ffmul K Q (w + 2 * c + 3 + 1) (w + 1) ((2 * w + 4 * c + 8) * (2 * w + 2))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (8 * c + 8) (by lib_nat) (by lib_nat)
  have ri := RIo K O h1 h10 Q hQ0 hQ1 h19 c w d
  have m := O.mul_le_mul_right _ _ (pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2))) ri
    (AreaLower.pw_nn K O Q hQ0 h1 _)
  have m2 := O.add_le_add _ _ _ _ m (O.le_refl (K.neg (K.mul (Bodd K (c + d))
    (K.mul (K.add (Ym K Q c w) (Yp K c w)) (pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)))))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m2 (N0Close.le_eq K O _ _ ?_))
  · unfold Td
    rw [show ∀ (A M B F1 F2 : R), K.mul A (K.add (K.mul M F1) (K.neg (K.mul B F2)))
        = K.add (K.mul M (K.mul A F1)) (K.neg (K.mul B (K.mul A F2))) from fun A M B F1 F2 => by lib_ring, e1, e3]
    unfold Dp Ym Yp
    rw [show pwR K Q 0 = K.one from rfl]
    generalize Modd K Q (c + d) = M; generalize Bodd K (c + d) = B
    generalize pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) = E
    generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 6)) = a1; generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 4)) = a3
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 2)) = a4
    generalize pwR K Q (4 * w + 10) = v1; generalize pwR K Q (8 * c + 8) = v4
    lib_ring
  · unfold Td
    rw [show ∀ (A M B F1 F2 : R), K.mul A (K.add (K.mul M F1) (K.neg (K.mul B F2)))
        = K.add (K.mul M (K.mul A F1)) (K.neg (K.mul B (K.mul A F2))) from fun A M B F1 F2 => by lib_ring, e2, e4]
    unfold Dm Ym Yp
    generalize Modd K Q (c + d) = M; generalize Bodd K (c + d) = B
    generalize pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) = E
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 4)) = a2; generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 4)) = a3
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 2)) = a4
    generalize pwR K Q (4 * w + 8 * c + 14) = v2; generalize pwR K Q (8 * c + 8) = v4
    lib_ring

end DiagOdd

#print axioms DiagOdd.Jo
#print axioms DiagOdd.Ho
#print axioms DiagOdd.SCo
#print axioms DiagOdd.CIo
#print axioms DiagOdd.RIo
#print axioms DiagOdd.crossCo
