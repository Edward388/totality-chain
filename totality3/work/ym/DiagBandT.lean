/-
  ym/DiagBandT — T45, G78m 6f-A′-2g: the term comparisons behind the band sums (20Q ≤ 19).  With y the outer
  index of a diagonal term,
    te1   Bp FF(y+1) ≤ Mp FF(y),                   y = p + 2 + s   (even n, diagonals c ≥ 1)
    te0   Bp FF(y+1) ≤ Ap FF(y),                   y = p + 6 + s   (even n, diagonal 0, t ≥ 5)
    to1   Bodd FF(y+1) ≤ Modd FF(y),               y = p + 2 + s   (odd n, pos c against neg c + 1)
    to0a  (2p+2) FF(z+1) ≤ (2p+3)Q^{4p+5} FF(z),   z = p + 6 + s   (odd n, diagonal 0, t ≥ 5)
    to0b  Bodd FF(y+1) ≤ (2p+3)Q^{4p+5} FF(y),     y = p + 7 + s
  each from one scalar bound (10Q⁷ ≤ 7, 3Q²³ ≤ 1, 5Q⁵ ≤ 4, 2Q²¹ ≤ 1, 3Q²⁵ ≤ 1) through gen_scale.
  Lean 4 core only, no axioms.
-/
import ym.DiagAsmE

namespace DiagBandT

open YMChain LinkIntegral SU2Char DiagStep DiagSum DiagOdd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem gen_scale (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (u v k0 a b j : Nat) (hu : 1 ≤ u) (hq : O.le (K.mul (cN K u) (pwR K Q k0)) (cN K v)) (h : a * v ≤ b * u) :
    O.le (K.mul (cN K a) (pwR K Q (j + k0))) (cN K b) := by
  have c1 := N0CellD.one_le_cN K O h1 u hu
  apply O.pos_cancel _ _ (cN K u) (O.le_trans _ _ _ h1 c1) (N0CellD.ne_of_one_le K O h1 h10 _ c1)
  have a1 : O.le (pwR K Q (j + k0)) (pwR K Q k0) := by
    have t := SmallQ.pw_anti K O h1 Q hQ0 hQ1 k0 j
    rw [show j + k0 = k0 + j by lib_nat]; exact t
  have a2 := O.mul_le_mul_right _ _ (cN K u)
    (N0CellC.mul_le_l K O _ _ (cN K a) (SU2CharExp.cN_nn K O h1 a) a1) (SU2CharExp.cN_nn K O h1 u)
  have a3 := N0CellC.mul_le_l K O _ _ (cN K a) (SU2CharExp.cN_nn K O h1 a) hq
  have a4 := SU2CharExp.cN_mono K O h1 (a * v) (b * u) h
  refine O.le_trans _ _ _ a2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a3
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a4 (N0Close.le_eq K O _ _ ?_)))))
  · generalize cN K a = x; generalize cN K u = y; generalize pwR K Q k0 = w; lib_ring
  · rw [SU2CharExp.cN_mul K a v]
  · rw [SU2CharExp.cN_mul K b u]

theorem te1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p s : Nat) :
    O.le (K.mul (Bp K p) (FF K Q (p + 2 + s + 1))) (K.mul (Mp K Q p) (FF K Q (p + 2 + s))) := by
  have g := gen_scale K O h1 h10 Q hQ0 hQ1 10 7 7 ((2 * p + 1) * (p + 2 + s + 1)) ((2 * p + 2) * (p + 2 + s)) (4 * s)
    (by lib_nat_le) (pq K O h1 h10 Q hQ0 h19 7 10 7 (by decide) (by decide)) (by lib_nat_le)
  have W0 : O.le K.zero (K.mul (cN K 4) (K.mul (pwR K Q (2 * (p + 2 + s) * (p + 2 + s))) (pwR K Q (4 * p + 3)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m := O.mul_le_mul_right _ _ _ g W0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold Bp FF
    rw [pw_split K Q (2 * (p + 2 + s) * (p + 2 + s) + (4 * p + 3)) (4 * s + 7)
        (2 * (p + 2 + s + 1) * (p + 2 + s + 1)) (by lib_nat),
      pw_split K Q (2 * (p + 2 + s) * (p + 2 + s)) (4 * p + 3) _ rfl,
      cN_split K 2 (2 * p + 1) (2 * (2 * p + 1)) rfl, cN_split K 2 (p + 2 + s + 1) (2 * (p + 2 + s + 1)) rfl,
      cN_split K (2 * p + 1) (p + 2 + s + 1) _ rfl, cN_split K 2 2 4 rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 1) = a; generalize cN K (p + 2 + s + 1) = b
    generalize pwR K Q (2 * (p + 2 + s) * (p + 2 + s)) = E; generalize pwR K Q (4 * p + 3) = U
    generalize pwR K Q (4 * s + 7) = V
    lib_ring
  · unfold Mp FF
    rw [cN_split K (2 * p + 2) (p + 2 + s) _ rfl, cN_split K 2 (p + 2 + s) (2 * (p + 2 + s)) rfl,
      cN_split K 2 2 4 rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 2) = a; generalize cN K (p + 2 + s) = b
    generalize pwR K Q (2 * (p + 2 + s) * (p + 2 + s)) = E; generalize pwR K Q (4 * p + 3) = U
    lib_ring

theorem te0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p s : Nat) :
    O.le (K.mul (Bp K p) (FF K Q (p + 6 + s + 1))) (K.mul (Ap K Q p) (FF K Q (p + 6 + s))) := by
  have g := gen_scale K O h1 h10 Q hQ0 hQ1 3 1 23 (2 * (2 * p + 1) * (p + 6 + s + 1)) ((2 * p + 2) * (p + 6 + s))
    (4 * s) (by lib_nat_le) (pq K O h1 h10 Q hQ0 h19 23 3 1 (by decide) (by decide)) (by lib_nat_le)
  have W0 : O.le K.zero (K.mul (cN K 2) (K.mul (pwR K Q (2 * (p + 6 + s) * (p + 6 + s))) (pwR K Q (4 * p + 3)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m := O.mul_le_mul_right _ _ _ g W0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold Bp FF
    rw [pw_split K Q (2 * (p + 6 + s) * (p + 6 + s) + (4 * p + 3)) (4 * s + 23)
        (2 * (p + 6 + s + 1) * (p + 6 + s + 1)) (by lib_nat),
      pw_split K Q (2 * (p + 6 + s) * (p + 6 + s)) (4 * p + 3) _ rfl,
      cN_split K (2 * (2 * p + 1)) (p + 6 + s + 1) _ rfl, cN_split K 2 (p + 6 + s + 1) (2 * (p + 6 + s + 1)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * (2 * p + 1)) = a; generalize cN K (p + 6 + s + 1) = b
    generalize pwR K Q (2 * (p + 6 + s) * (p + 6 + s)) = E; generalize pwR K Q (4 * p + 3) = U
    generalize pwR K Q (4 * s + 23) = V
    lib_ring
  · unfold Ap FF
    rw [cN_split K (2 * p + 2) (p + 6 + s) _ rfl, cN_split K 2 (p + 6 + s) (2 * (p + 6 + s)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 2) = a; generalize cN K (p + 6 + s) = b
    generalize pwR K Q (2 * (p + 6 + s) * (p + 6 + s)) = E; generalize pwR K Q (4 * p + 3) = U
    lib_ring

theorem to1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p s : Nat) :
    O.le (K.mul (Bodd K p) (FF K Q (p + 2 + s + 1))) (K.mul (Modd K Q p) (FF K Q (p + 2 + s))) := by
  have g := gen_scale K O h1 h10 Q hQ0 hQ1 5 4 5 ((2 * p + 2) * (p + 2 + s + 1)) ((2 * p + 3) * (p + 2 + s)) (4 * s)
    (by lib_nat_le) (pq K O h1 h10 Q hQ0 h19 5 5 4 (by decide) (by decide)) (by lib_nat_le)
  have W0 : O.le K.zero (K.mul (cN K 4) (K.mul (pwR K Q (2 * (p + 2 + s) * (p + 2 + s))) (pwR K Q (4 * p + 5)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m := O.mul_le_mul_right _ _ _ g W0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold Bodd FF
    rw [pw_split K Q (2 * (p + 2 + s) * (p + 2 + s) + (4 * p + 5)) (4 * s + 5)
        (2 * (p + 2 + s + 1) * (p + 2 + s + 1)) (by lib_nat),
      pw_split K Q (2 * (p + 2 + s) * (p + 2 + s)) (4 * p + 5) _ rfl,
      cN_split K 2 (2 * p + 2) (2 * (2 * p + 2)) rfl, cN_split K 2 (p + 2 + s + 1) (2 * (p + 2 + s + 1)) rfl,
      cN_split K (2 * p + 2) (p + 2 + s + 1) _ rfl, cN_split K 2 2 4 rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 2) = a; generalize cN K (p + 2 + s + 1) = b
    generalize pwR K Q (2 * (p + 2 + s) * (p + 2 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    generalize pwR K Q (4 * s + 5) = V
    lib_ring
  · unfold Modd FF
    rw [cN_split K (2 * p + 3) (p + 2 + s) _ rfl, cN_split K 2 (p + 2 + s) (2 * (p + 2 + s)) rfl,
      cN_split K 2 2 4 rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 3) = a; generalize cN K (p + 2 + s) = b
    generalize pwR K Q (2 * (p + 2 + s) * (p + 2 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    lib_ring

theorem to0a (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p s : Nat) :
    O.le (K.mul (cN K (2 * p + 2)) (FF K Q (p + 6 + s + 1)))
      (K.mul (K.mul (cN K (2 * p + 3)) (pwR K Q (4 * p + 5))) (FF K Q (p + 6 + s))) := by
  have g := gen_scale K O h1 h10 Q hQ0 hQ1 2 1 21 ((2 * p + 2) * (p + 6 + s + 1)) ((2 * p + 3) * (p + 6 + s)) (4 * s)
    (by lib_nat_le) (pq K O h1 h10 Q hQ0 h19 21 2 1 (by decide) (by decide)) (by lib_nat_le)
  have W0 : O.le K.zero (K.mul (cN K 2) (K.mul (pwR K Q (2 * (p + 6 + s) * (p + 6 + s))) (pwR K Q (4 * p + 5)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m := O.mul_le_mul_right _ _ _ g W0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold FF
    rw [pw_split K Q (2 * (p + 6 + s) * (p + 6 + s) + (4 * p + 5)) (4 * s + 21)
        (2 * (p + 6 + s + 1) * (p + 6 + s + 1)) (by lib_nat),
      pw_split K Q (2 * (p + 6 + s) * (p + 6 + s)) (4 * p + 5) _ rfl,
      cN_split K (2 * p + 2) (p + 6 + s + 1) _ rfl, cN_split K 2 (p + 6 + s + 1) (2 * (p + 6 + s + 1)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 2) = a; generalize cN K (p + 6 + s + 1) = b
    generalize pwR K Q (2 * (p + 6 + s) * (p + 6 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    generalize pwR K Q (4 * s + 21) = V
    lib_ring
  · unfold FF
    rw [cN_split K (2 * p + 3) (p + 6 + s) _ rfl, cN_split K 2 (p + 6 + s) (2 * (p + 6 + s)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 3) = a; generalize cN K (p + 6 + s) = b
    generalize pwR K Q (2 * (p + 6 + s) * (p + 6 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    lib_ring

theorem to0b (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p s : Nat) :
    O.le (K.mul (Bodd K p) (FF K Q (p + 7 + s + 1)))
      (K.mul (K.mul (cN K (2 * p + 3)) (pwR K Q (4 * p + 5))) (FF K Q (p + 7 + s))) := by
  have g := gen_scale K O h1 h10 Q hQ0 hQ1 3 1 25 (2 * (2 * p + 2) * (p + 7 + s + 1)) ((2 * p + 3) * (p + 7 + s))
    (4 * s) (by lib_nat_le) (pq K O h1 h10 Q hQ0 h19 25 3 1 (by decide) (by decide)) (by lib_nat_le)
  have W0 : O.le K.zero (K.mul (cN K 2) (K.mul (pwR K Q (2 * (p + 7 + s) * (p + 7 + s))) (pwR K Q (4 * p + 5)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m := O.mul_le_mul_right _ _ _ g W0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
  · unfold Bodd FF
    rw [pw_split K Q (2 * (p + 7 + s) * (p + 7 + s) + (4 * p + 5)) (4 * s + 25)
        (2 * (p + 7 + s + 1) * (p + 7 + s + 1)) (by lib_nat),
      pw_split K Q (2 * (p + 7 + s) * (p + 7 + s)) (4 * p + 5) _ rfl,
      cN_split K (2 * (2 * p + 2)) (p + 7 + s + 1) _ rfl, cN_split K 2 (p + 7 + s + 1) (2 * (p + 7 + s + 1)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * (2 * p + 2)) = a; generalize cN K (p + 7 + s + 1) = b
    generalize pwR K Q (2 * (p + 7 + s) * (p + 7 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    generalize pwR K Q (4 * s + 25) = V
    lib_ring
  · unfold FF
    rw [cN_split K (2 * p + 3) (p + 7 + s) _ rfl, cN_split K 2 (p + 7 + s) (2 * (p + 7 + s)) rfl]
    generalize cN K 2 = t; generalize cN K (2 * p + 3) = a; generalize cN K (p + 7 + s) = b
    generalize pwR K Q (2 * (p + 7 + s) * (p + 7 + s)) = E; generalize pwR K Q (4 * p + 5) = U
    lib_ring

end DiagBandT

#print axioms DiagBandT.gen_scale
#print axioms DiagBandT.te1
#print axioms DiagBandT.te0
#print axioms DiagBandT.to1
#print axioms DiagBandT.to0a
#print axioms DiagBandT.to0b
