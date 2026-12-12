/-
  ym/DiagSwOLC — T45, G78m 6f-A′-2f, odd n = 2p + 1, the lone diagonal while the diagonals switch on
  (L = p + 1 + j, ζ = p − j).  With M = Modd p, B = Bodd p,
      LONEo   FF N · (Td(M, B; ζ+1) + M·FF ζ) ≤ FF(N+1) · M·FF(ζ+1)              (N = L + 1)
  follows from LCo: M (FF(ζ+2) + FF ζ) ≤ B FF(ζ+1), in scalar form (p = ζ + j)
      LCos ζ j :  (2p+3) Q^{4j+3} ((ζ+2) Q^{8ζ+8} + ζ) ≤ (2p+2)(ζ+1).
  LCos holds for 20Q ≤ 19, j ≥ 1, ζ + j ≥ 2; the remaining case (ζ, j) = (0, 1) (p = 1, N = 4) is checked
  directly: 320Q⁴⁹ ≤ 128Q³⁴ + 200Q⁶¹, i.e. 40Q¹⁵ ≤ 16 + 25Q²⁷ (split at 5Q¹⁵ = 2).
    lco_step, lco_02, lco_11, lco_y1, lcos_all, lco_ff, lone_gen, lone_exco
  Lean 4 core only, no axioms.
-/
import ym.DiagSwLC
import ym.DiagOddStep

namespace DiagSwO

open YMChain LinkIntegral SU2Char DiagStep DiagSum DiagOdd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def LCos (Q : R) (z j : Nat) : Prop :=
  O.le (K.mul (K.mul (cN K (2 * (z + j) + 3)) (pwR K Q (4 * j + 3)))
      (K.add (K.mul (cN K (z + 2)) (pwR K Q (8 * z + 8))) (cN K z)))
    (K.mul (cN K (2 * (z + j) + 2)) (cN K (z + 1)))

theorem step_go (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (P k : Nat) (X Y : R) (hY : O.le K.zero Y)
    (h : O.le (K.mul (K.mul (cN K (2 * P + 3)) (pwR K Q k)) X) (K.mul (cN K (2 * P + 2)) Y)) :
    O.le (K.mul (K.mul (cN K (2 * P + 5)) (pwR K Q (k + 4))) X) (K.mul (cN K (2 * P + 4)) Y) := by
  have c1 := N0CellD.one_le_cN K O h1 (2 * P + 3) (by lib_nat_le)
  apply O.pos_cancel _ _ (cN K (2 * P + 3)) (O.le_trans _ _ _ h1 c1) (N0CellD.ne_of_one_le K O h1 h10 _ c1)
  have g0 : O.le K.zero (K.mul (cN K (2 * P + 5)) (pwR K Q 4)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 4)
  have s1 := O.mul_le_mul_right _ _ _ h g0
  have g1 : O.le (K.mul (cN K (2 * P + 5)) (pwR K Q 4)) (cN K (2 * P + 5)) :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _) (Tail.pw_le_one K O h1 Q hQ0 hQ1 4))
      (N0Close.le_eq K O _ _ (by generalize cN K (2 * P + 5) = x; lib_ring))
  have s2 := N0CellC.mul_le_l K O _ _ (K.mul (cN K (2 * P + 2)) Y)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hY) g1
  have s3 := O.mul_le_mul_right _ _ Y
    (SU2CharExp.cN_mono K O h1 ((2 * P + 2) * (2 * P + 5)) ((2 * P + 4) * (2 * P + 3)) (by lib_nat_le)) hY
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s3 (N0Close.le_eq K O _ _ ?_)))))
  · rw [pw_split K Q k 4 (k + 4) rfl]
    generalize cN K (2 * P + 5) = a; generalize cN K (2 * P + 3) = b; generalize pwR K Q k = u
    generalize pwR K Q 4 = v; lib_ring
  · rw [SU2CharExp.cN_mul K (2 * P + 2) (2 * P + 5)]
    generalize cN K (2 * P + 2) = a; generalize cN K (2 * P + 5) = b; lib_ring
  · rw [SU2CharExp.cN_mul K (2 * P + 4) (2 * P + 3)]
    generalize cN K (2 * P + 4) = a; generalize cN K (2 * P + 3) = b; lib_ring

theorem lco_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (z j : Nat) (h : LCos K O Q z j) : LCos K O Q z (j + 1) := by
  have s := step_go K O h1 h10 Q hQ0 hQ1 (z + j) (4 * j + 3) _ _ (SU2CharExp.cN_nn K O h1 (z + 1)) h
  unfold LCos
  rw [show 2 * (z + (j + 1)) + 3 = 2 * (z + j) + 5 by lib_nat, show 4 * (j + 1) + 3 = 4 * j + 3 + 4 by lib_nat,
    show 2 * (z + (j + 1)) + 2 = 2 * (z + j) + 4 by lib_nat]
  exact s

theorem lco_02 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : LCos K O Q 0 2 := by
  show O.le (K.mul (K.mul (cN K 7) (pwR K Q 11)) (K.add (K.mul (cN K 2) (pwR K Q 8)) (cN K 0)))
    (K.mul (cN K 6) (cN K 1))
  have a := pq K O h1 h10 Q hQ0 h19 19 14 6 (by decide) (by decide)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
  · rw [pw_split K Q 11 8 19 rfl, cN_split K 7 2 14 rfl, show cN K 0 = K.zero from rfl]
    generalize cN K 7 = a; generalize cN K 2 = b; generalize pwR K Q 11 = u; generalize pwR K Q 8 = v; lib_ring
  · rw [SU2CharExp.cN_one K]; generalize cN K 6 = a; lib_ring

theorem lco_11 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : LCos K O Q 1 1 := by
  show O.le (K.mul (K.mul (cN K 7) (pwR K Q 7)) (K.add (K.mul (cN K 3) (pwR K Q 16)) (cN K 1)))
    (K.mul (cN K 6) (cN K 2))
  have a := pq K O h1 h10 Q hQ0 h19 23 21 7 (by decide) (by decide)
  have b := pq K O h1 h10 Q hQ0 h19 7 7 5 (by decide) (by decide)
  have t := O.add_le_add _ _ _ _ a b
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  · rw [pw_split K Q 7 16 23 rfl, cN_split K 7 3 21 rfl, SU2CharExp.cN_one K]
    generalize cN K 7 = a; generalize cN K 3 = b; generalize pwR K Q 7 = u; generalize pwR K Q 16 = v; lib_ring
  · rw [← SU2Char.cN_add K 7 5, ← SU2CharExp.cN_mul K 6 2]
    try rfl

/-- 7(2y+9)(6 + 5(y+2)) ≤ 50(2y+8)(y+3), on the R side (difference 30y² + 161y + 192) -/
theorem nat_core_o (h1 : O.le K.zero K.one) (y : Nat) :
    O.le (cN K ((2 * y + 9) * (7 * (6 + 5 * (y + 2))))) (cN K ((2 * y + 8) * (y + 3) * 50)) := by
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have D0 : O.le K.zero (K.add (K.mul (K.add (K.mul (cN K 30) (cN K y)) (cN K 161)) (cN K y)) (cN K 192)) :=
    DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (cn 30) (cn y)) (cn 161))
      (cn y)) (cn 192)
  have a := O.add_le_add _ _ _ _ (O.le_refl (cN K ((2 * y + 9) * (7 * (6 + 5 * (y + 2)))))) D0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))
  · generalize cN K ((2 * y + 9) * (7 * (6 + 5 * (y + 2)))) = x; lib_ring
  · repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z

theorem lco_y1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (y : Nat) : LCos K O Q (y + 2) 1 := by
  unfold LCos
  rw [show 2 * (y + 2 + 1) + 3 = 2 * y + 9 by lib_nat, show 4 * 1 + 3 = 7 from rfl, show y + 2 + 2 = y + 4 by lib_nat,
    show 8 * (y + 2) + 8 = 8 * y + 24 by lib_nat, show 2 * (y + 2 + 1) + 2 = 2 * y + 8 by lib_nat,
    show y + 2 + 1 = y + 3 by lib_nat]
  have tb := DiagSw.tail_b K O h1 h10 Q hQ0 hQ1 h19 y
  have q7 := pq K O h1 h10 Q hQ0 h19 7 10 7 (by decide) (by decide)
  have c50 := N0CellD.one_le_cN K O h1 50 (by lib_nat_le)
  apply O.pos_cancel _ _ (cN K 50) (O.le_trans _ _ _ h1 c50) (N0CellD.ne_of_one_le K O h1 h10 _ c50)
  have Wnn : O.le K.zero (K.add (K.mul (cN K 5) (K.mul (cN K (y + 4)) (pwR K Q (8 * y + 24))))
      (K.mul (cN K 5) (cN K (y + 2)))) :=
    DiagBase.nn_add K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _
      (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
  have a1 := O.mul_le_mul_right _ _ _ q7 Wnn
  have a2 := N0CellC.mul_le_l K O _ _ (cN K 7) (SU2CharExp.cN_nn K O h1 7)
    (O.add_le_add _ _ _ _ tb (O.le_refl (K.mul (cN K 5) (cN K (y + 2)))))
  have a3 := O.le_trans _ _ _ a1 a2
  have a4 := N0CellC.mul_le_l K O _ _ (cN K (2 * y + 9)) (SU2CharExp.cN_nn K O h1 _) a3
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a4 (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (nat_core_o K O h1 y) (N0Close.le_eq K O _ _ ?_))))
  · rw [cN_split K 10 5 50 rfl, cN_split K 2 5 10 rfl]
    generalize cN K (2 * y + 9) = a; generalize cN K 5 = f; generalize cN K 2 = g; generalize pwR K Q 7 = u
    generalize cN K (y + 4) = b; generalize pwR K Q (8 * y + 24) = v; generalize cN K (y + 2) = d
    lib_ring
  · rw [SU2CharExp.cN_mul K (2 * y + 9) _, SU2CharExp.cN_mul K 7 _, SU2Char.cN_add K 6 _,
      SU2CharExp.cN_mul K 5 (y + 2)]
  · rw [SU2CharExp.cN_mul K ((2 * y + 8) * (y + 3)) 50, SU2CharExp.cN_mul K (2 * y + 8) (y + 3)]

theorem lcos_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (z j : Nat) (hj : 1 ≤ j) (h2 : 2 ≤ z + j) : LCos K O Q z j := by
  have up : ∀ z j0, LCos K O Q z j0 → ∀ d, LCos K O Q z (j0 + d) := by
    intro z j0 h0 d
    induction d with
    | zero => exact h0
    | succ d ih => exact lco_step K O h1 h10 Q hQ0 hQ1 z (j0 + d) ih
  obtain ⟨j', rfl⟩ := Nat.le.dest hj
  cases z with
  | zero =>
    cases j' with
    | zero => exact absurd h2 (by decide)
    | succ j' =>
      have u := up 0 2 (lco_02 K O h1 h10 Q hQ0 h19) j'
      rw [show 2 + j' = 1 + (j' + 1) by lib_nat] at u
      exact u
  | succ z =>
    cases z with
    | zero =>
      have u := up 1 1 (lco_11 K O h1 h10 Q hQ0 h19) j'
      exact u
    | succ y =>
      have u := up (y + 2) 1 (lco_y1 K O h1 h10 Q hQ0 hQ1 h19 y) j'
      exact u

/-- LCo in FF form: Modd p (FF(z+2) + FF z) ≤ Bodd p · FF(z+1), p = z + j -/
theorem lco_ff (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (z j : Nat) (h : LCos K O Q z j) :
    O.le (K.mul (Modd K Q (z + j)) (K.add (FF K Q (z + 2)) (FF K Q z)))
      (K.mul (Bodd K (z + j)) (FF K Q (z + 1))) := by
  unfold LCos at h
  have G0 : O.le K.zero (K.mul (cN K 4) (K.mul (pwR K Q (2 * z * z)) (pwR K Q (4 * z + 2)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have m1 := O.mul_le_mul_right _ _ _ h G0
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m1 (N0Close.le_eq K O _ _ ?_))
  · unfold Modd FF
    rw [cN_split K 2 (z + 2) (2 * (z + 2)) rfl, cN_split K 2 z (2 * z) rfl, cN_split K 2 2 4 rfl,
      pw_split K Q (2 * z * z) (8 * z + 8) (2 * (z + 2) * (z + 2)) (by lib_nat),
      pw_split K Q (4 * z + 2) (4 * j + 3) (4 * (z + j) + 5) (by lib_nat)]
    generalize cN K 2 = t; generalize cN K (z + 2) = a; generalize cN K z = b
    generalize cN K (2 * (z + j) + 3) = c; generalize pwR K Q (2 * z * z) = e
    generalize pwR K Q (8 * z + 8) = f; generalize pwR K Q (4 * z + 2) = g; generalize pwR K Q (4 * j + 3) = k
    lib_ring
  · unfold Bodd FF
    rw [cN_split K 2 (2 * (z + j) + 2) (2 * (2 * (z + j) + 2)) rfl, cN_split K 2 (z + 1) (2 * (z + 1)) rfl,
      cN_split K 2 2 4 rfl,
      pw_split K Q (2 * z * z) (4 * z + 2) (2 * (z + 1) * (z + 1)) (by lib_nat)]
    generalize cN K 2 = t; generalize cN K (2 * (z + j) + 2) = a; generalize cN K (z + 1) = b
    generalize pwR K Q (2 * z * z) = e; generalize pwR K Q (4 * z + 2) = g
    lib_ring

/-- the lone step from an LC-type bound, any M ≥ 0 and B -/
theorem lone_gen (h1 : O.le K.zero K.one) (Q M B : R) (hQ0 : O.le K.zero Q) (hM : O.le K.zero M) (z N : Nat)
    (h : O.le (K.mul M (K.add (FF K Q (z + 2)) (FF K Q z))) (K.mul B (FF K Q (z + 1)))) :
    O.le (K.mul (FF K Q N) (K.add (Td K Q M B (z + 1)) (K.mul M (FF K Q z))))
      (K.mul (FF K Q (N + 1)) (K.mul M (FF K Q (z + 1)))) := by
  have np := DiagBase.sub_np K O _ _ h
  have a := N0CellC.mul_le_l K O _ _ (FF K Q N) (ff_nn K O h1 Q hQ0 N) np
  have b := O.mul_nonneg _ _ (ff_nn K O h1 Q hQ0 (N + 1)) (O.mul_nonneg _ _ hM (ff_nn K O h1 Q hQ0 (z + 1)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) b))
  · show K.mul (FF K Q N) (K.add (K.add (K.mul M (FF K Q (z + 2))) (K.neg (K.mul B (FF K Q (z + 1)))))
        (K.mul M (FF K Q z)))
      = K.mul (FF K Q N) (K.add (K.mul M (K.add (FF K Q (z + 2)) (FF K Q z))) (K.neg (K.mul B (FF K Q (z + 1)))))
    generalize FF K Q N = F; generalize FF K Q (z + 2) = x2; generalize FF K Q (z + 1) = x1
    generalize FF K Q z = x0; lib_ring
  · generalize FF K Q N = F; lib_ring

/-- the exceptional lone step p = 1, ζ = 0, j = 1 (N = 4): 320Q⁴⁹ ≤ 128Q³⁴ + 200Q⁶¹ -/
theorem lone_exco (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    O.le (K.mul (FF K Q 4) (K.add (Td K Q (Modd K Q 1) (Bodd K 1) 1) (K.mul (Modd K Q 1) (FF K Q 0))))
      (K.mul (FF K Q 5) (K.mul (Modd K Q 1) (FF K Q 1))) := by
  have pw := fun k => AreaLower.pw_nn K O Q hQ0 h1 k
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  -- the bracket 16 + 25Q²⁷ − 40Q¹⁵ ≥ 0
  have br : O.le K.zero (K.add (K.add (cN K 16) (K.mul (cN K 25) (pwR K Q 27))) (K.neg (K.mul (cN K 40) (pwR K Q 15)))) := by
    apply AltSum.le_sub K O
    cases O.le_total (K.mul (cN K 5) (pwR K Q 15)) (cN K 2) with
    | inl hA =>
      have a := N0CellC.mul_le_l K O _ _ (cN K 8) (cn 8) hA
      have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ (cn 25) (pw 27))
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))
      · rw [cN_split K 8 5 40 rfl]; generalize cN K 8 = x; generalize cN K 5 = y; generalize pwR K Q 15 = u
        generalize K.mul (cN K 25) (pwR K Q 27) = w; lib_ring
      · rw [cN_split K 8 2 16 rfl]
    | inr hB =>
      -- 10Q¹⁵ ≤ 25Q²⁷ from 2 ≤ 5Q¹⁵ ≤ 5Q¹²; 30Q¹⁵ ≤ 16
      have q12 := SmallQ.pw_anti K O h1 Q hQ0 hQ1 12 3
      have m12 : O.le (K.mul (cN K 5) (pwR K Q 15)) (K.mul (cN K 5) (pwR K Q 12)) :=
        N0CellC.mul_le_l K O _ _ (cN K 5) (cn 5) q12
      have x1 := O.mul_le_mul_right _ _ (K.mul (cN K 5) (pwR K Q 15)) (O.le_trans _ _ _ hB m12)
        (O.mul_nonneg _ _ (cn 5) (pw 15))
      have c30 := pq K O h1 h10 Q hQ0 h19 15 30 16 (by decide) (by decide)
      have t := O.add_le_add _ _ _ _ c30 x1
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
      · rw [show cN K 40 = K.add (cN K 30) (K.mul (cN K 2) (cN K 5)) by
          rw [← SU2CharExp.cN_mul K 2 5, ← SU2Char.cN_add K 30 (2 * 5)]]
        generalize cN K 30 = x; generalize cN K 2 = y; generalize cN K 5 = f; generalize pwR K Q 15 = u
        generalize pwR K Q 12 = v; generalize pwR K Q 27 = w; lib_ring
      · rw [pw_split K Q 15 12 27 (by lib_nat), cN_split K 5 5 25 rfl]
        generalize cN K 16 = x; generalize cN K 5 = f; generalize pwR K Q 15 = u; generalize pwR K Q 12 = v
        lib_ring
  have E := O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 8) (pw 34)) br
  apply ThetaLow.le_of_sub K O
  refine O.le_trans _ _ _ E (N0Close.le_eq K O _ _ ?_)
  show _ = K.add (K.mul (K.mul (cN K 10) (pwR K Q 50))
      (K.mul (K.mul (cN K 2) (K.mul (cN K 5) (pwR K Q 9))) (K.mul (cN K 2) (pwR K Q 2))))
    (K.neg (K.mul (K.mul (cN K 8) (pwR K Q 32))
      (K.add (K.add (K.mul (K.mul (cN K 2) (K.mul (cN K 5) (pwR K Q 9))) (K.mul (cN K 4) (pwR K Q 8)))
          (K.neg (K.mul (cN K 8) (K.mul (cN K 2) (pwR K Q 2)))))
        (K.mul (K.mul (cN K 2) (K.mul (cN K 5) (pwR K Q 9))) (K.mul (cN K 0) (pwR K Q 0))))))
  rw [N0BandM.pwR_pw K Q 50, N0BandM.pwR_pw K Q 9, N0BandM.pwR_pw K Q 2, N0BandM.pwR_pw K Q 32,
    N0BandM.pwR_pw K Q 8, N0BandM.pwR_pw K Q 0, N0BandM.pwR_pw K Q 34, N0BandM.pwR_pw K Q 27,
    N0BandM.pwR_pw K Q 15]
  unfold SU2Char.cN
  ring_z

end DiagSwO

#print axioms DiagSwO.step_go
#print axioms DiagSwO.lco_step
#print axioms DiagSwO.lco_02
#print axioms DiagSwO.lco_11
#print axioms DiagSwO.nat_core_o
#print axioms DiagSwO.lco_y1
#print axioms DiagSwO.lcos_all
#print axioms DiagSwO.lco_ff
#print axioms DiagSwO.lone_gen
#print axioms DiagSwO.lone_exco
