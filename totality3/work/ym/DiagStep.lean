/-
  ym/DiagStep — T45, G78m 6f-A′-2f (box → L = ∞), the per-diagonal step comparison with the common ratio
  λ = F(s)/F(s − 2), F(2k) = 2k Q^{2k²}, in cross-multiplied form.  With
      FF k = F(2k) = (2k) Q^{2k·k},        Td M B k = M·FF(k+1) − B·FF k     (one diagonal term at y = 2k + 2),
  the step from s to s + 2 shifts every diagonal index by one, and
    cross0   FF k · Td M B (k+1) ≤ FF(k+1) · Td M B k                 (c = 0 diagonal, any M ≥ 0, any B)
    crossC   FF N · Td M B (w+2) ≤ FF(N+1) · Td M B (w+1),  N = w + 2c + 3   (diagonal c + 1 ≥ 1)
             for M = 2(2p+2)Q^{4p+3}, B = 2(2p+1), p = c + 1 + d, 0 ≤ Q, 20Q ≤ 19.
  The proof of crossC: cancel the common power Q^{e}, e = 2N² + 2(w+2)², to the reduced form (RI)
      M·Dp + B·Ym ≤ M·Dm + B·Yp;
  if Dp ≤ Dm it is termwise; otherwise it follows from the p = c + 1 form (CI) since (2c+3)M ≤ B·(2c+4)Q^{4c+7}.
  CI splits into a constant part and a part carrying 1 − Q^{8c+4} = (1 − Q⁴)Σ_{j<2c+1} Q^{4j}; the latter is
  the case split caseB with 0 ≤ σ ≤ 2c + 1 and the scalar bound SC, which reduces (w-monotone) to
      H c : 2(2c+4)(2c+1) Q^{4c+17} ≤ (2c+3)(2c+1 + Q^{8c+4})     (c = 0 from 4Q¹³ ≤ 3; c ≥ 1 from J by induction)
      J c : 4(c+3) Q^{4c+21} ≤ 2c + 5                               (c = 0: 12Q²¹ ≤ 5)
  Lean 4 core only, no axioms.
-/
import ym.Unimodal
import ym.HeatLR8G

namespace DiagStep

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_split (Q : R) (a b n : Nat) (h : a + b = n) : pwR K Q n = K.mul (pwR K Q a) (pwR K Q b) := by
  rw [← h]; exact GKS.pwR_add K Q a b

theorem cN_split (a b n : Nat) (h : a * b = n) : cN K n = K.mul (cN K a) (cN K b) := by
  rw [← h]; exact SU2CharExp.cN_mul K a b

theorem cN_sum (a b n : Nat) (h : a + b = n) : cN K n = K.add (cN K a) (cN K b) := by
  rw [← h]; exact SU2Char.cN_add K a b

def FF (Q : R) (k : Nat) : R := K.mul (cN K (2 * k)) (pwR K Q (2 * k * k))

def Td (Q M B : R) (k : Nat) : R := K.add (K.mul M (FF K Q (k + 1))) (K.neg (K.mul B (FF K Q k)))

theorem ff_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k : Nat) : O.le K.zero (FF K Q k) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

/-- products of two FF's, with the power split as Q^f · Q^e -/
theorem ffmul (Q : R) (i j a e f : Nat) (ha : 2 * i * (2 * j) = a) (he : 2 * i * i + 2 * j * j = e + f) :
    K.mul (FF K Q i) (FF K Q j) = K.mul (K.mul (cN K a) (pwR K Q f)) (pwR K Q e) := by
  unfold FF
  have hp : K.mul (pwR K Q (2 * i * i)) (pwR K Q (2 * j * j)) = K.mul (pwR K Q e) (pwR K Q f) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add, he]
  have hc : K.mul (cN K (2 * i)) (cN K (2 * j)) = cN K a := by
    rw [← SU2CharExp.cN_mul K (2 * i) (2 * j), ha]
  rw [show K.mul (K.mul (cN K (2 * i)) (pwR K Q (2 * i * i))) (K.mul (cN K (2 * j)) (pwR K Q (2 * j * j)))
      = K.mul (K.mul (cN K (2 * i)) (cN K (2 * j))) (K.mul (pwR K Q (2 * i * i)) (pwR K Q (2 * j * j))) by
    generalize cN K (2 * i) = x1; generalize cN K (2 * j) = x2
    generalize pwR K Q (2 * i * i) = x3; generalize pwR K Q (2 * j * j) = x4; lib_ring, hp, hc]
  generalize cN K a = x1; generalize pwR K Q e = x2; generalize pwR K Q f = x3; lib_ring

/-- log-concavity of F: F(2k)F(2k+4) ≤ F(2k+2)² -/
theorem ff_sq (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (k : Nat) :
    O.le (K.mul (FF K Q k) (FF K Q (k + 1 + 1))) (K.mul (FF K Q (k + 1)) (FF K Q (k + 1))) := by
  rw [ffmul K Q k (k + 1 + 1) (2 * k * (2 * (k + 1 + 1))) (2 * (k + 1) * (k + 1) + 2 * (k + 1) * (k + 1)) 4 rfl
      (by lib_nat),
    ffmul K Q (k + 1) (k + 1) (2 * (k + 1) * (2 * (k + 1))) (2 * (k + 1) * (k + 1) + 2 * (k + 1) * (k + 1)) 0 rfl
      (by lib_nat)]
  have hq4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have hn := SU2CharExp.cN_mono K O h1 (2 * k * (2 * (k + 1 + 1))) (2 * (k + 1) * (2 * (k + 1))) (by lib_nat_le)
  have m1 := N0CellC.mul_le_l K O _ _ (cN K (2 * k * (2 * (k + 1 + 1)))) (SU2CharExp.cN_nn K O h1 _) hq4
  have m2 := O.le_trans _ _ _ m1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
    generalize cN K (2 * k * (2 * (k + 1 + 1))) = x; lib_ring)) hn)
  have m3 := O.mul_le_mul_right _ _ (pwR K Q (2 * (k + 1) * (k + 1) + 2 * (k + 1) * (k + 1))) m2
    (AreaLower.pw_nn K O Q hQ0 h1 _)
  refine O.le_trans _ _ _ m3 (N0Close.le_eq K O _ _ ?_)
  rw [show pwR K Q 0 = K.one from rfl]
  generalize cN K (2 * (k + 1) * (2 * (k + 1))) = x; generalize pwR K Q (2 * (k + 1) * (k + 1) + 2 * (k + 1) * (k + 1)) = y
  lib_ring

/-- **c = 0**: F(s−2)·N ≤ F(s)·T on the top diagonal (y = s) -/
theorem cross0 (h1 : O.le K.zero K.one) (Q M B : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hM : O.le K.zero M) (k : Nat) :
    O.le (K.mul (FF K Q k) (Td K Q M B (k + 1))) (K.mul (FF K Q (k + 1)) (Td K Q M B k)) := by
  have a := N0CellC.mul_le_l K O _ _ M hM (ff_sq K O h1 Q hQ0 hQ1 k)
  have b := O.add_le_add _ _ _ _ a (O.le_refl (K.neg (K.mul B (K.mul (FF K Q k) (FF K Q (k + 1))))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))
  · unfold Td
    generalize FF K Q k = x; generalize FF K Q (k + 1) = y; generalize FF K Q (k + 1 + 1) = z; lib_ring
  · unfold Td
    generalize FF K Q k = x; generalize FF K Q (k + 1) = y; lib_ring

/-! ### numeric bounds from 20Q ≤ 19 -/

theorem pq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (k a b : Nat) (hab : a * 19 ^ k ≤ b * 20 ^ k) (hk : 1 ≤ 20 ^ k) :
    O.le (K.mul (cN K a) (pwR K Q k)) (cN K b) := by
  have y0 : O.le K.zero (K.mul (cN K 20) Q) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 20) hQ0
  have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h19 k
  rw [GKS2.pwR_mul K, PairNMidE.pw_cN K, PairNMidE.pw_cN K] at pm
  have c1 := N0CellD.one_le_cN K O h1 (20 ^ k) hk
  apply O.pos_cancel _ _ (cN K (20 ^ k)) (O.le_trans _ _ _ h1 c1) (N0CellD.ne_of_one_le K O h1 h10 _ c1)
  have b1 := N0CellC.mul_le_l K O _ _ (cN K a) (SU2CharExp.cN_nn K O h1 a) pm
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b1
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K a _).symm)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hab) (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K b _)))))
  generalize cN K a = x; generalize cN K (20 ^ k) = y; generalize pwR K Q k = z; lib_ring

theorem J (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) :
    ∀ c, O.le (K.mul (cN K (4 * (c + 3))) (pwR K Q (4 * c + 21))) (cN K (2 * c + 5))
  | 0 => pq K O h1 h10 Q hQ0 h19 21 12 5 (by decide) (by decide)
  | c + 1 => by
    have ih := J h1 h10 Q hQ0 hQ1 h19 c
    have cpos := N0CellD.one_le_cN K O h1 (c + 3) (by lib_nat_le)
    apply O.pos_cancel _ _ (cN K (c + 3)) (O.le_trans _ _ _ h1 cpos) (N0CellD.ne_of_one_le K O h1 h10 _ cpos)
    -- (4(c+4) Q^{4c+25}) (c+3) = (4(c+3) Q^{4c+21}) · ((c+4) Q⁴)
    have e1 : K.mul (K.mul (cN K (4 * (c + 1 + 3))) (pwR K Q (4 * (c + 1) + 21))) (cN K (c + 3))
        = K.mul (K.mul (cN K (4 * (c + 3))) (pwR K Q (4 * c + 21))) (K.mul (cN K (c + 4)) (pwR K Q 4)) := by
      rw [pw_split K Q (4 * c + 21) 4 (4 * (c + 1) + 21) (by lib_nat)]
      have hc : K.mul (cN K (4 * (c + 1 + 3))) (cN K (c + 3)) = K.mul (cN K (4 * (c + 3))) (cN K (c + 4)) := by
        rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, show 4 * (c + 1 + 3) * (c + 3) = 4 * (c + 3) * (c + 4) by lib_nat]
      rw [show ∀ (a p q b : R), K.mul (K.mul a (K.mul p q)) b = K.mul (K.mul a b) (K.mul p q) from
        fun a p q b => by lib_ring, hc]
      generalize cN K (4 * (c + 3)) = x; generalize cN K (c + 4) = y
      generalize pwR K Q (4 * c + 21) = z; generalize pwR K Q 4 = u; lib_ring
    have q4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
    have t1 : O.le (K.mul (cN K (c + 4)) (pwR K Q 4)) (cN K (c + 4)) :=
      O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _) q4)
        (N0Close.le_eq K O _ _ (by generalize cN K (c + 4) = x; lib_ring))
    have s1 := O.mul_le_mul_right _ _ (K.mul (cN K (c + 4)) (pwR K Q 4)) ih (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 4))
    have s2 := N0CellC.mul_le_l K O _ _ (cN K (2 * c + 5)) (SU2CharExp.cN_nn K O h1 _) t1
    rw [e1]
    refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K (2 * c + 5) (c + 4)).symm)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ ((2 * (c + 1) + 5) * (c + 3)) (by lib_nat_le))
        (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K _ _)))))

theorem H (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c : Nat) :
    O.le (K.mul (cN K (2 * (2 * c + 4) * (2 * c + 1))) (pwR K Q (4 * c + 17)))
      (K.mul (cN K (2 * c + 3)) (K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)))) := by
  have q4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have q4n := AreaLower.pw_nn K O Q hQ0 h1 4
  cases c with
  | zero =>
    show O.le (K.mul (cN K 8) (pwR K Q 17)) (K.mul (cN K 3) (K.add (cN K 1) (pwR K Q 4)))
    have n13 := pq K O h1 h10 Q hQ0 h19 13 4 3 (by decide) (by decide)
    have a := N0CellC.mul_le_l K O _ _ (K.mul (cN K 2) (pwR K Q 4))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) q4n) n13
    have b := N0CellC.mul_le_l K O _ _ (cN K 3) (SU2CharExp.cN_nn K O h1 3) q4
    have b2 := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 3) (pwR K Q 4))) b
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b2 (N0Close.le_eq K O _ _ ?_))))
    · rw [pw_split K Q 4 13 17 rfl, cN_split K 2 4 8 rfl]
      generalize cN K 2 = x; generalize cN K 4 = y; generalize pwR K Q 4 = u; generalize pwR K Q 13 = v; lib_ring
    · rw [show cN K 3 = K.add K.one (K.add K.one (K.add K.one K.zero)) from rfl,
        show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
      generalize pwR K Q 4 = u; lib_ring
    · rw [SU2CharExp.cN_one K]
      generalize cN K 3 = x; generalize pwR K Q 4 = u; lib_ring
  | succ c =>
    have j := J K O h1 h10 Q hQ0 hQ1 h19 c
    have a := N0CellC.mul_le_l K O _ _ (cN K (2 * c + 3)) (SU2CharExp.cN_nn K O h1 _) j
    have u0 := AreaLower.pw_nn K O Q hQ0 h1 (8 * (c + 1) + 4)
    have b : O.le (K.mul (cN K (2 * (c + 1) + 1)) (cN K (2 * c + 5)))
        (K.mul (cN K (2 * (c + 1) + 3)) (K.add (cN K (2 * (c + 1) + 1)) (pwR K Q (8 * (c + 1) + 4)))) := by
      have t := N0CellC.mul_le_l K O _ _ (cN K (2 * (c + 1) + 3)) (SU2CharExp.cN_nn K O h1 _)
        (O.add_le_add _ _ _ _ (O.le_refl (cN K (2 * (c + 1) + 1))) u0)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t
      rw [show 2 * (c + 1) + 3 = 2 * c + 5 by lib_nat]
      generalize cN K (2 * (c + 1) + 1) = x; generalize cN K (2 * c + 5) = y; lib_ring
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ ?_) b))
    · rw [show 4 * (c + 1) + 17 = 4 * c + 21 by lib_nat,
        cN_split K (2 * c + 3) (4 * (c + 3)) (2 * (2 * (c + 1) + 4) * (2 * (c + 1) + 1)) (by lib_nat)]
      generalize cN K (2 * c + 3) = x; generalize cN K (4 * (c + 3)) = y; generalize pwR K Q (4 * c + 21) = z
      lib_ring
    · rw [show 2 * (c + 1) + 1 = 2 * c + 3 by lib_nat]

/-- the scalar bound SC (all w): k1 (2w+4) Q^{4c+7} Q^{4w+10} (2c+1) ≤ (2c+3)(2w+2)(2c+1 + Q^{8c+4}) -/
theorem SC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w : Nat) :
    O.le (K.mul (K.mul (K.mul (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7))) (pwR K Q (4 * w + 10)))
        (cN K (2 * w + 4))) (cN K (2 * c + 1)))
      (K.mul (K.mul (cN K (2 * c + 3)) (cN K (2 * w + 2))) (K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)))) := by
  -- (2w+4) Q^{4w+4} ≤ (4w+4) Q⁴
  have r1 : O.le (K.mul (cN K (2 * w + 4)) (pwR K Q (4 + 4 * w))) (K.mul (cN K (4 * w + 4)) (pwR K Q 4)) := by
    have x1 := N0CellC.mul_le_l K O _ _ (cN K (2 * w + 4)) (SU2CharExp.cN_nn K O h1 _)
      (SmallQ.pw_anti K O h1 Q hQ0 hQ1 4 (4 * w))
    exact O.le_trans _ _ _ x1 (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (by lib_nat_le))
      (AreaLower.pw_nn K O Q hQ0 h1 4))
  have hh := H K O h1 h10 Q hQ0 hQ1 h19 c
  have pre := N0CellC.mul_le_l K O _ _ (K.mul (K.mul (cN K (2 * c + 4)) (cN K (2 * c + 1))) (pwR K Q (4 * c + 13)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
      (AreaLower.pw_nn K O Q hQ0 h1 _)) r1
  have post := N0CellC.mul_le_l K O _ _ (cN K (2 * w + 2)) (SU2CharExp.cN_nn K O h1 _) hh
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pre (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ post (N0Close.le_eq K O _ _ ?_))))
  · rw [pw_split K Q (4 * c + 3) 4 (4 * c + 7) (by lib_nat), pw_split K Q (4 + 4 * w) 6 (4 * w + 10) (by lib_nat),
      pw_split K Q (4 * c + 3) 10 (4 * c + 13) (by lib_nat), pw_split K Q 4 6 10 rfl]
    generalize cN K (2 * c + 4) = x1; generalize cN K (2 * c + 1) = x2; generalize cN K (2 * w + 4) = x3
    generalize pwR K Q (4 * c + 3) = y1; generalize pwR K Q 4 = y2; generalize pwR K Q 6 = y3
    generalize pwR K Q (4 + 4 * w) = y4; lib_ring
  · rw [cN_split K 2 (2 * w + 2) (4 * w + 4) (by lib_nat),
      cN_split K 2 ((2 * c + 4) * (2 * c + 1)) (2 * (2 * c + 4) * (2 * c + 1)) (by lib_nat),
      cN_split K (2 * c + 4) (2 * c + 1) _ rfl, pw_split K Q (4 * c + 13) 4 (4 * c + 17) (by lib_nat)]
    generalize cN K (2 * c + 4) = x1; generalize cN K (2 * c + 1) = x2; generalize cN K (2 * w + 2) = x3
    generalize cN K 2 = x4; generalize pwR K Q (4 * c + 13) = y1; generalize pwR K Q 4 = y2; lib_ring
  · generalize cN K (2 * c + 3) = x1; generalize cN K (2 * w + 2) = x2
    generalize K.add (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)) = y; lib_ring

/-- the case split: if K1·m ≤ K2(m+U), 0 ≤ σ ≤ m, then K1 σ ≤ K2(σ + U) -/
theorem caseB (K1 K2 σ m U : R) (hσ0 : O.le K.zero σ) (hσm : O.le σ m) (hU : O.le K.zero U)
    (hK2 : O.le K.zero K2) (hsc : O.le (K.mul K1 m) (K.mul K2 (K.add m U))) :
    O.le (K.mul K1 σ) (K.mul K2 (K.add σ U)) := by
  cases O.le_total K1 K2 with
  | inl h =>
    have a := O.mul_le_mul_right _ _ _ h hσ0
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ hK2 hU)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring
  | inr h =>
    have d0 := AltSum.le_sub K O _ _ h
    have a := N0CellC.mul_le_l K O _ _ _ d0 hσm
    have b := O.add_le_add _ _ _ _ (O.le_refl (K.mul K2 σ)) a
    have c := O.add_le_add _ _ _ _ hsc (O.le_refl (K.add (K.mul K2 σ) (K.neg (K.mul K2 m))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring

/-! ### the geometric sum σ = Σ_{j<m} Q^{4j} -/

def sig (Q : R) (m : Nat) : R := QBinom.sumN K (fun j => pwR K Q (4 * j)) m

theorem geo (Q : R) : ∀ m, K.mul (K.add K.one (K.neg (pwR K Q 4))) (sig K Q m) = K.add K.one (K.neg (pwR K Q (4 * m)))
  | 0 => by
    show K.mul (K.add K.one (K.neg (pwR K Q 4))) K.zero = K.add K.one (K.neg K.one)
    generalize pwR K Q 4 = u; lib_ring
  | m + 1 => by
    show K.mul (K.add K.one (K.neg (pwR K Q 4))) (K.add (sig K Q m) (pwR K Q (4 * m)))
      = K.add K.one (K.neg (pwR K Q (4 * (m + 1))))
    have ih := geo Q m
    rw [show 4 * (m + 1) = 4 * m + 4 by lib_nat, GKS.pwR_add K Q (4 * m) 4]
    rw [show K.mul (K.add K.one (K.neg (pwR K Q 4))) (K.add (sig K Q m) (pwR K Q (4 * m)))
        = K.add (K.mul (K.add K.one (K.neg (pwR K Q 4))) (sig K Q m))
            (K.mul (K.add K.one (K.neg (pwR K Q 4))) (pwR K Q (4 * m))) by
      generalize sig K Q m = s; generalize pwR K Q 4 = u; generalize pwR K Q (4 * m) = v; lib_ring, ih]
    generalize pwR K Q 4 = u; generalize pwR K Q (4 * m) = v; lib_ring

theorem sig_bd (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) :
    ∀ m, O.le K.zero (sig K Q m) ∧ O.le (sig K Q m) (cN K m)
  | 0 => ⟨O.le_refl _, O.le_refl _⟩
  | m + 1 => by
    have ih := sig_bd h1 Q hQ0 hQ1 m
    refine ⟨?_, ?_⟩
    · have a := O.add_le_add _ _ _ _ ih.1 (AreaLower.pw_nn K O Q hQ0 h1 (4 * m))
      exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) a
    · have a := O.add_le_add _ _ _ _ ih.2 (Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * m))
      refine O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_)
      rw [SU2Char.cN_add K m 1, SU2CharExp.cN_one K]

/-! ### the reduced inequality at p = c + 1 (CI) -/

def Dp (Q : R) (c w : Nat) : R := K.mul (cN K ((2 * w + 4 * c + 6) * (2 * w + 6))) (pwR K Q (4 * w + 10))
def Dm (Q : R) (c w : Nat) : R := K.mul (cN K ((2 * w + 4 * c + 8) * (2 * w + 4))) (pwR K Q (4 * w + 8 * c + 14))
def Yp (c w : Nat) : R := cN K ((2 * w + 4 * c + 6) * (2 * w + 4))
def Ym (Q : R) (c w : Nat) : R := K.mul (cN K ((2 * w + 4 * c + 8) * (2 * w + 2))) (pwR K Q (8 * c + 8))


theorem CI (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w : Nat) :
    O.le (K.mul (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7))) (K.add (Dp K Q c w) (K.neg (Dm K Q c w))))
      (K.mul (cN K (2 * c + 3)) (K.add (Yp K c w) (K.neg (Ym K Q c w)))) := by
  have hq4 := Tail.pw_le_one K O h1 Q hQ0 hQ1 4
  have om0 := AltSum.le_sub K O _ _ hq4
  have sb := sig_bd K O h1 Q hQ0 hQ1 (2 * c + 1)
  have hg := geo K Q (2 * c + 1)
  rw [show 4 * (2 * c + 1) = 8 * c + 4 by lib_nat] at hg
  have U0 := AreaLower.pw_nn K O Q hQ0 h1 (8 * c + 4)
  -- part A: the constant terms
  have pA : O.le (K.mul (K.mul (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7))) (pwR K Q (4 * w + 10)))
      (cN K (8 * c + 4))) (K.mul (cN K (2 * c + 3)) (cN K (8 * c + 8))) := by
    have z1 := Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * c + 7)
    have z2 := Tail.pw_le_one K O h1 Q hQ0 hQ1 (4 * w + 10)
    have zz : O.le (K.mul (pwR K Q (4 * c + 7)) (pwR K Q (4 * w + 10))) K.one :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ z1 (AreaLower.pw_nn K O Q hQ0 h1 _))
        (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul _)) z2)
    have a := N0CellC.mul_le_l K O _ _ (K.mul (cN K (2 * c + 4)) (cN K (8 * c + 4)))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)) zz
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
      (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 ((2 * c + 4) * (8 * c + 4))
        ((2 * c + 3) * (8 * c + 8)) (by lib_nat_le)) (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K _ _)))))
    · generalize cN K (2 * c + 4) = x1; generalize cN K (8 * c + 4) = x2
      generalize pwR K Q (4 * c + 7) = y1; generalize pwR K Q (4 * w + 10) = y2; lib_ring
    · rw [SU2CharExp.cN_mul K (2 * c + 4) (8 * c + 4)]
      generalize cN K (2 * c + 4) = x1; generalize cN K (8 * c + 4) = x2; lib_ring
  -- part B: the terms carrying 1 − Q⁴
  have K2nn : O.le K.zero (K.mul (cN K (2 * c + 3)) (cN K (2 * w + 2))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)
  have bB := caseB K O _ _ (sig K Q (2 * c + 1)) (cN K (2 * c + 1)) (pwR K Q (8 * c + 4)) sb.1 sb.2 U0 K2nn
    (SC K O h1 h10 Q hQ0 hQ1 h19 c w)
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
    generalize cN K (8 * c + 4) = n1; generalize cN K (2 * c + 4) = k1; generalize pwR K Q (4 * c + 7) = Z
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
    generalize cN K (8 * c + 8) = n2; generalize cN K (2 * c + 3) = k2; generalize cN K (2 * c + 1) = m
    lib_ring

/-! ### the reduced inequality for every p ≥ c + 1 (RI) and the cross form -/

def Mp (Q : R) (p : Nat) : R := K.mul (cN K 2) (K.mul (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)))
def Bp (p : Nat) : R := cN K (2 * (2 * p + 1))

theorem RI (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w d : Nat) :
    O.le (K.add (K.mul (Mp K Q (c + 1 + d)) (Dp K Q c w)) (K.mul (Bp K (c + 1 + d)) (Ym K Q c w)))
      (K.add (K.mul (Mp K Q (c + 1 + d)) (Dm K Q c w)) (K.mul (Bp K (c + 1 + d)) (Yp K c w))) := by
  have Mnn : O.le K.zero (Mp K Q (c + 1 + d)) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _)
      (AreaLower.pw_nn K O Q hQ0 h1 _))
  have Bnn : O.le K.zero (Bp K (c + 1 + d)) := SU2CharExp.cN_nn K O h1 _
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
    have ci := CI K O h1 h10 Q hQ0 hQ1 h19 c w
    have dnn := AltSum.le_sub K O _ _ h
    have key : O.le (K.mul (cN K (2 * c + 3)) (Mp K Q (c + 1 + d)))
        (K.mul (Bp K (c + 1 + d)) (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7)))) := by
      have an := SmallQ.pw_anti K O h1 Q hQ0 hQ1 (4 * c + 7) (4 * d)
      rw [show 4 * c + 7 + 4 * d = 4 * (c + 1 + d) + 3 by lib_nat] at an
      have a := N0CellC.mul_le_l K O _ _ (cN K (2 * (2 * c + 3) * (2 * (c + 1 + d) + 2))) (SU2CharExp.cN_nn K O h1 _) an
      have b := O.mul_le_mul_right _ _ (pwR K Q (4 * c + 7))
        (SU2CharExp.cN_mono K O h1 (2 * (2 * c + 3) * (2 * (c + 1 + d) + 2)) (2 * (2 * (c + 1 + d) + 1) * (2 * c + 4))
          (by lib_nat_le)) (AreaLower.pw_nn K O Q hQ0 h1 _)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ b
        (N0Close.le_eq K O _ _ ?_)))
      · unfold Mp
        rw [cN_split K (2 * (2 * c + 3)) (2 * (c + 1 + d) + 2) _ rfl, cN_split K 2 (2 * c + 3) _ rfl]
        generalize cN K 2 = x1; generalize cN K (2 * c + 3) = x2; generalize cN K (2 * (c + 1 + d) + 2) = x3
        generalize pwR K Q (4 * (c + 1 + d) + 3) = y; lib_ring
      · unfold Bp
        rw [cN_split K (2 * (2 * (c + 1 + d) + 1)) (2 * c + 4) _ rfl]
        generalize cN K (2 * (2 * (c + 1 + d) + 1)) = x1; generalize cN K (2 * c + 4) = x2
        generalize pwR K Q (4 * c + 7) = y; lib_ring
    have s1 := O.mul_le_mul_right _ _ _ key dnn
    have s2 := N0CellC.mul_le_l K O _ _ (Bp K (c + 1 + d)) Bnn ci
    have c3 := N0CellD.one_le_cN K O h1 (2 * c + 3) (by lib_nat_le)
    have core : O.le (K.mul (Mp K Q (c + 1 + d)) (K.add (Dp K Q c w) (K.neg (Dm K Q c w))))
        (K.mul (Bp K (c + 1 + d)) (K.add (Yp K c w) (K.neg (Ym K Q c w)))) := by
      apply O.pos_cancel _ _ (cN K (2 * c + 3)) (O.le_trans _ _ _ h1 c3) (N0CellD.ne_of_one_le K O h1 h10 _ c3)
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _
        (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
      · generalize Mp K Q (c + 1 + d) = M; generalize Dp K Q c w = x; generalize Dm K Q c w = y
        generalize cN K (2 * c + 3) = k; lib_ring
      · generalize Bp K (c + 1 + d) = B; generalize Dp K Q c w = x; generalize Dm K Q c w = y
        generalize K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7)) = z; lib_ring
      · generalize Bp K (c + 1 + d) = B; generalize Yp K c w = x; generalize Ym K Q c w = y
        generalize cN K (2 * c + 3) = k; lib_ring
    have f := O.add_le_add _ _ _ _ core
      (O.le_refl (K.add (K.mul (Mp K Q (c + 1 + d)) (Dm K Q c w)) (K.mul (Bp K (c + 1 + d)) (Ym K Q c w))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ f (N0Close.le_eq K O _ _ ?_))
    · generalize Mp K Q (c + 1 + d) = M; generalize Bp K (c + 1 + d) = B; generalize Dp K Q c w = x
      generalize Dm K Q c w = y; generalize Ym K Q c w = z; lib_ring
    · generalize Mp K Q (c + 1 + d) = M; generalize Bp K (c + 1 + d) = B; generalize Yp K c w = x
      generalize Dm K Q c w = y; generalize Ym K Q c w = z; lib_ring

/-- **diagonal c + 1 ≥ 1**: F(s−2)·N ≤ F(s)·T, s = 2(N+1), N = w + 2c + 3, for p = c + 1 + d and 20Q ≤ 19 -/
theorem crossC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (c w d N : Nat) (hN : w + 2 * c + 3 = N) :
    O.le (K.mul (FF K Q N) (Td K Q (Mp K Q (c + 1 + d)) (Bp K (c + 1 + d)) (w + 2)))
      (K.mul (FF K Q (N + 1)) (Td K Q (Mp K Q (c + 1 + d)) (Bp K (c + 1 + d)) (w + 1))) := by
  subst hN
  have e1 := ffmul K Q (w + 2 * c + 3) (w + 2 + 1) ((2 * w + 4 * c + 6) * (2 * w + 6))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (4 * w + 10) (by lib_nat) (by lib_nat)
  have e3 := ffmul K Q (w + 2 * c + 3) (w + 2) ((2 * w + 4 * c + 6) * (2 * w + 4))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) 0 (by lib_nat) (by lib_nat)
  have e2 := ffmul K Q (w + 2 * c + 3 + 1) (w + 1 + 1) ((2 * w + 4 * c + 8) * (2 * w + 4))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (4 * w + 8 * c + 14) (by lib_nat) (by lib_nat)
  have e4 := ffmul K Q (w + 2 * c + 3 + 1) (w + 1) ((2 * w + 4 * c + 8) * (2 * w + 2))
    (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) (8 * c + 8) (by lib_nat) (by lib_nat)
  have ri := RI K O h1 h10 Q hQ0 hQ1 h19 c w d
  have m := O.mul_le_mul_right _ _ (pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2))) ri
    (AreaLower.pw_nn K O Q hQ0 h1 _)
  have m2 := O.add_le_add _ _ _ _ m (O.le_refl (K.neg (K.mul (Bp K (c + 1 + d))
    (K.mul (K.add (Ym K Q c w) (Yp K c w)) (pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)))))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m2 (N0Close.le_eq K O _ _ ?_))
  · unfold Td
    rw [show ∀ (A M B F1 F2 : R), K.mul A (K.add (K.mul M F1) (K.neg (K.mul B F2)))
        = K.add (K.mul M (K.mul A F1)) (K.neg (K.mul B (K.mul A F2))) from fun A M B F1 F2 => by lib_ring, e1, e3]
    unfold Dp Ym Yp
    rw [show pwR K Q 0 = K.one from rfl]
    generalize Mp K Q (c + 1 + d) = M; generalize Bp K (c + 1 + d) = B
    generalize pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) = E
    generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 6)) = a1; generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 4)) = a3
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 2)) = a4
    generalize pwR K Q (4 * w + 10) = v1; generalize pwR K Q (8 * c + 8) = v4
    lib_ring
  · unfold Td
    rw [show ∀ (A M B F1 F2 : R), K.mul A (K.add (K.mul M F1) (K.neg (K.mul B F2)))
        = K.add (K.mul M (K.mul A F1)) (K.neg (K.mul B (K.mul A F2))) from fun A M B F1 F2 => by lib_ring, e2, e4]
    unfold Dm Ym Yp
    generalize Mp K Q (c + 1 + d) = M; generalize Bp K (c + 1 + d) = B
    generalize pwR K Q (2 * (w + 2 * c + 3) * (w + 2 * c + 3) + 2 * (w + 2) * (w + 2)) = E
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 4)) = a2; generalize cN K ((2 * w + 4 * c + 6) * (2 * w + 4)) = a3
    generalize cN K ((2 * w + 4 * c + 8) * (2 * w + 2)) = a4
    generalize pwR K Q (4 * w + 8 * c + 14) = v2; generalize pwR K Q (8 * c + 8) = v4
    lib_ring

end DiagStep

#print axioms DiagStep.ffmul
#print axioms DiagStep.ff_sq
#print axioms DiagStep.cross0
#print axioms DiagStep.pq
#print axioms DiagStep.J
#print axioms DiagStep.H
#print axioms DiagStep.SC
#print axioms DiagStep.caseB
#print axioms DiagStep.geo
#print axioms DiagStep.sig_bd
#print axioms DiagStep.CI
#print axioms DiagStep.RI
#print axioms DiagStep.crossC
