/-
  ym/DiagSwLC — T45, G78m 6f-A′-2f, even n = 2p, the steps while the diagonals switch on (L = p + j ≤ 2p).
  At such a step every diagonal c < j compares as in DiagStep (cross0, crossC) and diagonal j, which has only its
  positive term at L, compares through the lone inequality
      LONE   FF N · (Td(Mp, Bp; z+2) + Mp·FF(z+1)) ≤ FF(N+1) · Mp·FF(z+2)        (z = p − j − 1, N = L)
  which follows from LC: Mp (FF(z+3) + FF(z+1)) ≤ Bp FF(z+2), in scalar form (p = z + m + 2, j = m + 1)
      LCs z m :  (2p+2) Q^{4m+5} ((z+3) Q^{8z+16} + (z+1)) ≤ (2p+1)(z+2).
  LCs holds for 20Q ≤ 19 except at (z, m) = (0, 0) (p = 2), where LONE is checked directly:
    lc_step   LCs z m ⇒ LCs z (m+1)          ((2p+1)(2p+4) ≤ (2p+3)(2p+2), Q⁴ ≤ 1)
    lc_01     LCs 0 1                         (8Q⁹ ≤ 6, 24Q²⁵ ≤ 8)
    lc_y0     LCs (y+1) 0                     (5(y+4)Q^{8y+24} ≤ 6 by induction, 5Q⁵ ≤ 4)
    lone_exc  LONE at p = 2, z = m = 0        (9Q²¹ + 3Q⁵ ≤ 5 + 8Q²⁵)
  Lean 4 core only, no axioms.
-/
import ym.DiagBase
import ym.RingZ

namespace DiagSw

open YMChain LinkIntegral SU2Char DiagStep DiagSum

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def LCs (Q : R) (z m : Nat) : Prop :=
  O.le (K.mul (K.mul (cN K (2 * (z + m + 2) + 2)) (pwR K Q (4 * m + 5)))
      (K.add (K.mul (cN K (z + 3)) (pwR K Q (8 * z + 16))) (cN K (z + 1))))
    (K.mul (cN K (2 * (z + m + 2) + 1)) (cN K (z + 2)))

theorem step_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (P k : Nat) (X Y : R) (hY : O.le K.zero Y)
    (h : O.le (K.mul (K.mul (cN K (2 * P + 2)) (pwR K Q k)) X) (K.mul (cN K (2 * P + 1)) Y)) :
    O.le (K.mul (K.mul (cN K (2 * P + 4)) (pwR K Q (k + 4))) X) (K.mul (cN K (2 * P + 3)) Y) := by
  have c1 := N0CellD.one_le_cN K O h1 (2 * P + 2) (by lib_nat_le)
  apply O.pos_cancel _ _ (cN K (2 * P + 2)) (O.le_trans _ _ _ h1 c1) (N0CellD.ne_of_one_le K O h1 h10 _ c1)
  have g0 : O.le K.zero (K.mul (cN K (2 * P + 4)) (pwR K Q 4)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 4)
  have s1 := O.mul_le_mul_right _ _ _ h g0
  have g1 : O.le (K.mul (cN K (2 * P + 4)) (pwR K Q 4)) (cN K (2 * P + 4)) :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _) (Tail.pw_le_one K O h1 Q hQ0 hQ1 4))
      (N0Close.le_eq K O _ _ (by generalize cN K (2 * P + 4) = x; lib_ring))
  have s2 := N0CellC.mul_le_l K O _ _ (K.mul (cN K (2 * P + 1)) Y)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hY) g1
  have s3 := O.mul_le_mul_right _ _ Y
    (SU2CharExp.cN_mono K O h1 ((2 * P + 1) * (2 * P + 4)) ((2 * P + 3) * (2 * P + 2)) (by lib_nat_le)) hY
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s3 (N0Close.le_eq K O _ _ ?_)))))
  · rw [pw_split K Q k 4 (k + 4) rfl]
    generalize cN K (2 * P + 4) = a; generalize cN K (2 * P + 2) = b; generalize pwR K Q k = u
    generalize pwR K Q 4 = v; lib_ring
  · rw [SU2CharExp.cN_mul K (2 * P + 1) (2 * P + 4)]
    generalize cN K (2 * P + 1) = a; generalize cN K (2 * P + 4) = b; lib_ring
  · rw [SU2CharExp.cN_mul K (2 * P + 3) (2 * P + 2)]
    generalize cN K (2 * P + 3) = a; generalize cN K (2 * P + 2) = b; lib_ring

theorem lcs_nn (h1 : O.le K.zero K.one) (z : Nat) : O.le K.zero (cN K (z + 2)) := SU2CharExp.cN_nn K O h1 _

theorem lc_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (z m : Nat) (h : LCs K O Q z m) : LCs K O Q z (m + 1) := by
  have s := step_gen K O h1 h10 Q hQ0 hQ1 (z + m + 2) (4 * m + 5) _ _ (lcs_nn K O h1 z) h
  unfold LCs
  rw [show 2 * (z + (m + 1) + 2) + 2 = 2 * (z + m + 2) + 4 by lib_nat, show 4 * (m + 1) + 5 = 4 * m + 5 + 4 by lib_nat,
    show 2 * (z + (m + 1) + 2) + 1 = 2 * (z + m + 2) + 3 by lib_nat]
  exact s

theorem lc_01 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : LCs K O Q 0 1 := by
  show O.le (K.mul (K.mul (cN K 8) (pwR K Q 9)) (K.add (K.mul (cN K 3) (pwR K Q 16)) (cN K 1)))
    (K.mul (cN K 7) (cN K 2))
  have a := pq K O h1 h10 Q hQ0 h19 25 24 8 (by decide) (by decide)
  have b := pq K O h1 h10 Q hQ0 h19 9 8 6 (by decide) (by decide)
  have t := O.add_le_add _ _ _ _ a b
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · rw [pw_split K Q 9 16 25 rfl, cN_split K 8 3 24 rfl, SU2CharExp.cN_one K]
    generalize cN K 8 = a; generalize cN K 3 = b; generalize pwR K Q 9 = u; generalize pwR K Q 16 = v; lib_ring
  · rw [← SU2Char.cN_add K 8 6, ← SU2CharExp.cN_mul K 7 2]
    try rfl

/-- 5 (y+4) Q^{8y+24} ≤ 6 -/
theorem tail_b (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    ∀ y, O.le (K.mul (cN K 5) (K.mul (cN K (y + 4)) (pwR K Q (8 * y + 24)))) (cN K 6)
  | 0 => by
    have a := pq K O h1 h10 Q hQ0 h19 24 20 6 (by decide) (by decide)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) a
    show K.mul (cN K 5) (K.mul (cN K 4) (pwR K Q 24)) = K.mul (cN K 20) (pwR K Q 24)
    rw [cN_split K 5 4 20 rfl]
    generalize cN K 5 = a; generalize cN K 4 = b; generalize pwR K Q 24 = u; lib_ring
  | y + 1 => by
    have ih := tail_b h1 h10 Q hQ0 hQ1 h19 y
    -- (y+5) Q⁸ ≤ y + 4 from 5Q⁸ ≤ 4
    have q8 := pq K O h1 h10 Q hQ0 h19 8 5 4 (by decide) (by decide)
    have r : O.le (K.mul (cN K (y + 5)) (pwR K Q 8)) (cN K (y + 4)) := by
      have c5 := N0CellD.one_le_cN K O h1 5 (by lib_nat_le)
      apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
      have m := N0CellC.mul_le_l K O _ _ (cN K (y + 5)) (SU2CharExp.cN_nn K O h1 _) q8
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _
        (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K (y + 5) 4).symm)
        (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 ((y + 5) * 4) ((y + 4) * 5) (by lib_nat_le))
          (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K (y + 4) 5)))))
      generalize cN K 5 = a; generalize cN K (y + 5) = b; generalize pwR K Q 8 = u; lib_ring
    have m := O.mul_le_mul_right _ _ (pwR K Q (8 * y + 24)) r (AreaLower.pw_nn K O Q hQ0 h1 _)
    have m2 := N0CellC.mul_le_l K O _ _ (cN K 5) (SU2CharExp.cN_nn K O h1 5) m
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m2 ih)
    rw [show y + 1 + 4 = y + 5 by lib_nat, pw_split K Q 8 (8 * y + 24) (8 * (y + 1) + 24) (by lib_nat)]
    generalize cN K 5 = a; generalize cN K (y + 5) = b; generalize pwR K Q 8 = u
    generalize pwR K Q (8 * y + 24) = v; lib_ring

/-- (2y+8)·4·(6 + 5(y+2)) ≤ 25(2y+7)(y+3), on the R side (difference 10y² + 37y + 13) -/
theorem nat_core (h1 : O.le K.zero K.one) (y : Nat) :
    O.le (cN K ((2 * y + 8) * (4 * (6 + 5 * (y + 2))))) (cN K ((2 * y + 7) * (y + 3) * 25)) := by
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have D0 : O.le K.zero (K.add (K.mul (K.add (K.mul (cN K 10) (cN K y)) (cN K 37)) (cN K y)) (cN K 13)) :=
    DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (cn 10) (cn y)) (cn 37))
      (cn y)) (cn 13)
  have a := O.add_le_add _ _ _ _ (O.le_refl (cN K ((2 * y + 8) * (4 * (6 + 5 * (y + 2)))))) D0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
  · generalize cN K ((2 * y + 8) * (4 * (6 + 5 * (y + 2)))) = x; lib_ring
  · repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z

theorem lc_y0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (y : Nat) : LCs K O Q (y + 1) 0 := by
  unfold LCs
  rw [show 2 * (y + 1 + 0 + 2) + 2 = 2 * y + 8 by lib_nat, show 4 * 0 + 5 = 5 from rfl, show y + 1 + 3 = y + 4 by lib_nat,
    show 8 * (y + 1) + 16 = 8 * y + 24 by lib_nat, show y + 1 + 1 = y + 2 by lib_nat,
    show 2 * (y + 1 + 0 + 2) + 1 = 2 * y + 7 by lib_nat, show y + 1 + 2 = y + 3 by lib_nat]
  have tb := tail_b K O h1 h10 Q hQ0 hQ1 h19 y
  have q5 := pq K O h1 h10 Q hQ0 h19 5 5 4 (by decide) (by decide)
  have c25 := N0CellD.one_le_cN K O h1 25 (by lib_nat_le)
  apply O.pos_cancel _ _ (cN K 25) (O.le_trans _ _ _ h1 c25) (N0CellD.ne_of_one_le K O h1 h10 _ c25)
  -- 25·LHS = (2y+8)·(5Q⁵)·(5(y+4)Q^{8y+24} + 5(y+2))
  have Wnn : O.le K.zero (K.add (K.mul (cN K 5) (K.mul (cN K (y + 4)) (pwR K Q (8 * y + 24))))
      (K.mul (cN K 5) (cN K (y + 2)))) :=
    DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _
      (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
  have a1 := O.mul_le_mul_right _ _ _ q5 Wnn
  have a2 := N0CellC.mul_le_l K O _ _ (cN K 4) (SU2CharExp.cN_nn K O h1 4)
    (O.add_le_add _ _ _ _ tb (O.le_refl (K.mul (cN K 5) (cN K (y + 2)))))
  have a3 := O.le_trans _ _ _ a1 a2
  have a4 := N0CellC.mul_le_l K O _ _ (cN K (2 * y + 8)) (SU2CharExp.cN_nn K O h1 _) a3
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a4 (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _
      (nat_core K O h1 y)
      (N0Close.le_eq K O _ _ ?_))))
  · rw [cN_split K 5 5 25 rfl]
    generalize cN K (2 * y + 8) = a; generalize cN K 5 = f; generalize pwR K Q 5 = u
    generalize cN K (y + 4) = b; generalize pwR K Q (8 * y + 24) = v; generalize cN K (y + 2) = d; lib_ring
  · rw [SU2CharExp.cN_mul K (2 * y + 8) _, SU2CharExp.cN_mul K 4 _, SU2Char.cN_add K 6 _,
      SU2CharExp.cN_mul K 5 (y + 2)]
  · rw [SU2CharExp.cN_mul K ((2 * y + 7) * (y + 3)) 25, SU2CharExp.cN_mul K (2 * y + 7) (y + 3)]

theorem lcs_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z m : Nat) (hzm : 1 ≤ z + m) : LCs K O Q z m := by
  have up : ∀ z m0, LCs K O Q z m0 → ∀ d, LCs K O Q z (m0 + d) := by
    intro z m0 h0 d
    induction d with
    | zero => exact h0
    | succ d ih => exact lc_step K O h1 h10 Q hQ0 hQ1 z (m0 + d) ih
  cases z with
  | zero =>
    cases m with
    | zero => exact absurd hzm (by decide)
    | succ m =>
      have u := up 0 1 (lc_01 K O h1 h10 Q hQ0 h19) m
      rw [show 1 + m = m + 1 by lib_nat] at u
      exact u
  | succ y =>
    have u := up (y + 1) 0 (lc_y0 K O h1 h10 Q hQ0 hQ1 h19 y) m
    rw [show 0 + m = m by lib_nat] at u
    exact u

/-- LC in FF form: Mp(p)(FF(z+3) + FF(z+1)) ≤ Bp(p) FF(z+2), p = z + m + 2 -/
theorem lc_ff (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (z m : Nat) (h : LCs K O Q z m) :
    O.le (K.mul (Mp K Q (z + m + 2)) (K.add (FF K Q (z + 3)) (FF K Q (z + 1))))
      (K.mul (Bp K (z + m + 2)) (FF K Q (z + 2))) := by
  unfold LCs at h
  have G0 : O.le K.zero (K.mul (cN K 4) (K.mul (pwR K Q (2 * (z + 1) * (z + 1))) (pwR K Q (4 * z + 6)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m1 := O.mul_le_mul_right _ _ _ h G0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m1 (N0Close.le_eq K O _ _ ?_))
  · unfold Mp FF
    rw [cN_split K 2 (z + 3) (2 * (z + 3)) rfl, cN_split K 2 (z + 1) (2 * (z + 1)) rfl, cN_split K 2 2 4 rfl,
      pw_split K Q (2 * (z + 1) * (z + 1)) (8 * z + 16) (2 * (z + 3) * (z + 3)) (by lib_nat),
      pw_split K Q (4 * z + 6) (4 * m + 5) (4 * (z + m + 2) + 3) (by lib_nat)]
    generalize cN K 2 = t; generalize cN K (z + 3) = a; generalize cN K (z + 1) = b
    generalize cN K (2 * (z + m + 2) + 2) = c; generalize pwR K Q (2 * (z + 1) * (z + 1)) = e
    generalize pwR K Q (8 * z + 16) = f; generalize pwR K Q (4 * z + 6) = g; generalize pwR K Q (4 * m + 5) = k
    lib_ring
  · unfold Bp FF
    rw [cN_split K 2 (2 * (z + m + 2) + 1) (2 * (2 * (z + m + 2) + 1)) rfl, cN_split K 2 (z + 2) (2 * (z + 2)) rfl,
      cN_split K 2 2 4 rfl,
      pw_split K Q (2 * (z + 1) * (z + 1)) (4 * z + 6) (2 * (z + 2) * (z + 2)) (by lib_nat)]
    generalize cN K 2 = t; generalize cN K (2 * (z + m + 2) + 1) = a; generalize cN K (z + 2) = b
    generalize pwR K Q (2 * (z + 1) * (z + 1)) = e; generalize pwR K Q (4 * z + 6) = g
    lib_ring

/-- the lone step from LC -/
theorem lone_of_lc (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (z m N : Nat)
    (h : O.le (K.mul (Mp K Q (z + m + 2)) (K.add (FF K Q (z + 3)) (FF K Q (z + 1))))
      (K.mul (Bp K (z + m + 2)) (FF K Q (z + 2)))) :
    O.le (K.mul (FF K Q N) (K.add (Td K Q (Mp K Q (z + m + 2)) (Bp K (z + m + 2)) (z + 2))
        (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 1)))))
      (K.mul (FF K Q (N + 1)) (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 2)))) := by
  have Mnn : O.le K.zero (Mp K Q (z + m + 2)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
      (AreaLower.pw_nn K O Q hQ0 h1 _))
  have np := DiagBase.sub_np K O _ _ h
  have a := N0CellC.mul_le_l K O _ _ (FF K Q N) (ff_nn K O h1 Q hQ0 N) np
  have b := O.mul_nonneg _ _ (ff_nn K O h1 Q hQ0 (N + 1)) (O.mul_nonneg _ _ Mnn (ff_nn K O h1 Q hQ0 (z + 2)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) b))
  · show K.mul (FF K Q N) (K.add (K.add (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 3)))
          (K.neg (K.mul (Bp K (z + m + 2)) (FF K Q (z + 2))))) (K.mul (Mp K Q (z + m + 2)) (FF K Q (z + 1))))
      = K.mul (FF K Q N) (K.add (K.mul (Mp K Q (z + m + 2)) (K.add (FF K Q (z + 3)) (FF K Q (z + 1))))
          (K.neg (K.mul (Bp K (z + m + 2)) (FF K Q (z + 2)))))
    generalize FF K Q N = F; generalize Mp K Q (z + m + 2) = M; generalize Bp K (z + m + 2) = B
    generalize FF K Q (z + 3) = x3; generalize FF K Q (z + 2) = x2; generalize FF K Q (z + 1) = x1
    lib_ring
  · generalize FF K Q N = F; lib_ring

/-- the exceptional lone step p = 2, z = m = 0 (N = 3): 9Q²¹ + 3Q⁵ ≤ 5 + 8Q²⁵ times 48Q²⁶ -/
theorem lone_exc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    O.le (K.mul (FF K Q 3) (K.add (Td K Q (Mp K Q 2) (Bp K 2) 2) (K.mul (Mp K Q 2) (FF K Q 1))))
      (K.mul (FF K Q 4) (K.mul (Mp K Q 2) (FF K Q 2))) := by
  have om := fun k => AltSum.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ0 hQ1 k)
  have pw := fun k => AreaLower.pw_nn K O Q hQ0 h1 k
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have T := AltSum.le_sub K O _ _ (pq K O h1 h10 Q hQ0 h19 21 8 3 (by decide) (by decide))
  have T5 : O.le K.zero (K.add (pwR K Q 4) (K.neg (pwR K Q 5))) :=
    AltSum.le_sub K O _ _ (SmallQ.pw_anti K O h1 Q hQ0 hQ1 4 1)
  -- E = 48Q²⁶ (1 + (3 − 8Q²¹)(1 − Q⁴) + (1 − Q²¹) + 3(Q⁴ − Q⁵))
  have E := O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 48) (pw 26)) (DiagBase.nn_add K O _ _ (DiagBase.nn_add K O _ _
    (DiagBase.nn_add K O _ _ h1 (O.mul_nonneg _ _ T (om 4))) (om 21)) (O.mul_nonneg _ _ (cn 3) T5))
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ E (N0Close.le_eq K O _ _ ?_)
  show _ = K.add (K.mul (K.mul (cN K 8) (pwR K Q 32))
      (K.mul (K.mul (cN K 2) (K.mul (cN K 6) (pwR K Q 11))) (K.mul (cN K 4) (pwR K Q 8))))
    (K.neg (K.mul (K.mul (cN K 6) (pwR K Q 18))
      (K.add (K.add (K.mul (K.mul (cN K 2) (K.mul (cN K 6) (pwR K Q 11))) (K.mul (cN K 6) (pwR K Q 18)))
          (K.neg (K.mul (cN K 10) (K.mul (cN K 4) (pwR K Q 8)))))
        (K.mul (K.mul (cN K 2) (K.mul (cN K 6) (pwR K Q 11))) (K.mul (cN K 2) (pwR K Q 2))))))
  rw [N0BandM.pwR_pw K Q 32, N0BandM.pwR_pw K Q 11, N0BandM.pwR_pw K Q 8, N0BandM.pwR_pw K Q 18,
    N0BandM.pwR_pw K Q 2, N0BandM.pwR_pw K Q 26, N0BandM.pwR_pw K Q 21, N0BandM.pwR_pw K Q 4,
    N0BandM.pwR_pw K Q 5]
  unfold SU2Char.cN
  ring_z

end DiagSw

#print axioms DiagSw.step_gen
#print axioms DiagSw.lcs_nn
#print axioms DiagSw.lc_step
#print axioms DiagSw.lc_01
#print axioms DiagSw.tail_b
#print axioms DiagSw.nat_core
#print axioms DiagSw.lc_y0
#print axioms DiagSw.lcs_all
#print axioms DiagSw.lc_ff
#print axioms DiagSw.lone_of_lc
#print axioms DiagSw.lone_exc
