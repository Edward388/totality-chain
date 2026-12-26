/-
  ym/HeatLowPf — T45, MK-dec step M7: the strict gain of one heat-kernel product, for 19/20 ≤ P0 < 1.
    cc_hc       the box coefficients cc are a positive multiple of the product coefficients hc
    th3_ub      (1 − Q) ϑ₃(N) + 2 Q^{N+1} ≤ 1 + Q, so the box constant A is bounded uniformly in the length
    c0_ub       (1 − Q) w c(0) ≤ 4 in every large box;  cn_ub  c(n) ≤ (n+1) c(0)
    cc_low      c(n) is bounded below by its first term, uniformly in the length
    box_margin  TT(n) ≥ D (n+2) Q^{2n} for n ≤ k + 1 in every large box (k the crossover index)
    row_low     that margin gives the row at n with the gain η^{w(n)}
    heat_half   **for every large L there is η < 1 with MKSplit.HeatHalf P0 L η**
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.HeatHalfJoin
import ym.HeatMargin
import ym.VLrClose

namespace HeatLowPf

open YMChain LinkIntegral SU2Char HeatR HeatPair MigdalCone CgSplit VLrRec VBoxRec VGgCore VLrBaseB HeatMargin HeatHalfJoin MKSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## the box coefficients and the product coefficients -/

def kp (Q : R) : R := K.mul (cN K 4) (K.mul (cN K 4) (pwR K (K.mul Q Q) 2))

theorem cc_hc (Q : R) (L n : Nat) : cc K Q L n = K.mul (kp K Q) (hc K Q L n) := by
  cases halves n with
  | inl h =>
    obtain ⟨p, hp⟩ := h
    subst hp
    have e : K.mul (cN K 4) (K.mul (hc K Q L (2 * p)) (pwR K (K.mul Q Q) 2)) = CE K Q L p := HeatAsmG.cgc_evenG K Q p L
    rw [cc_even, ← e]
    unfold VBoxRec.four kp
    lib_ring
  | inr h =>
    obtain ⟨p, hp⟩ := h
    subst hp
    have e : K.mul (cN K 4) (K.mul (hc K Q L (2 * p + 1)) (pwR K (K.mul Q Q) 2)) = CO K Q L p := HeatAsmG.cgc_oddG K Q p L
    rw [cc_odd, ← e]
    unfold VBoxRec.four kp
    lib_ring

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
theorem kp_pos (Q : R) (hQ : YMChain.Pos K O Q) : YMChain.Pos K O (kp K Q) :=
  B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 3) (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 3)
    (VLrSeq.pos_pwR K O h1 h10 _ (B2Box.pos_mul K O _ _ hQ hQ) 2))

/-! ## upper bounds, uniform in the length -/

include h1 in
theorem th3_ub (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) : ∀ N,
    O.le (K.add (K.mul (K.add K.one (K.neg Q)) (ThetaBound3.th3 K Q N)) (K.mul (AltDiff.two K) (pwR K Q (N + 1)))) (K.add K.one Q)
  | 0 => by
    refine R2aAbs.leq K O _ _ ?_
    show K.add (K.mul (K.add K.one (K.neg Q)) K.one) (K.mul (K.add K.one K.one) (K.mul K.one Q)) = K.add K.one Q
    lib_ring
  | N + 1 => by
    have ih := th3_ub Q hQ hQ1 N
    have d := VHPart.le_sub K O _ _ hQ1
    have p : O.le (pwR K Q ((N + 1) * (N + 1))) (pwR K Q (N + 1)) := ConeBound.pw_anti K O h1 Q hQ hQ1 _ _ (by
      rw [show (N + 1) * (N + 1) = N + 1 + (N + 1) * N by lib_nat]
      exact Nat.le_add_right _ _)
    have t2 : O.le K.zero (AltDiff.two K) := HeatGoodL.add_nn K O _ _ h1 h1
    have s := O.mul_nonneg _ _ (O.mul_nonneg _ _ t2 d) (VHPart.le_sub K O _ _ p)
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ih) s) ?_
    show _ = K.add (K.add K.one Q) (K.neg (K.add (K.mul (K.add K.one (K.neg Q))
      (K.add (ThetaBound3.th3 K Q N) (K.mul (AltDiff.two K) (pwR K Q ((N + 1) * (N + 1)))))) (K.mul (AltDiff.two K) (K.mul (pwR K Q (N + 1)) Q))))
    generalize ThetaBound3.th3 K Q N = T
    generalize pwR K Q ((N + 1) * (N + 1)) = a
    generalize pwR K Q (N + 1) = b
    generalize AltDiff.two K = t
    lib_ring

include h1 h10 in
theorem c0_abs (δ w A V η G0 : R) (hδ : O.le K.zero δ) (hw : O.le K.zero w) (hw1 : O.le w K.one) (hA : O.le K.zero A)
    (hA2 : O.le (K.mul δ A) (cN K 2))
    (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A)) (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hu0 : O.le G0 (K.add (K.add V (K.neg (K.mul (cN K 0) A))) η)) : O.le (K.mul (K.mul δ w) G0) (cN K 4) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have y := VHPart.le_sub K O _ _ hw1
  have a1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 20) (O.mul_nonneg _ _ hδ hw)) (VHPart.le_sub K O _ _ hu0)
  have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 10) hδ) (VHPart.le_sub K O _ _ hV)
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hδ hw) (VHPart.le_sub K O _ _ hη)
  have a4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hδ hA) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 10) y)
    (O.mul_nonneg _ _ y (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ h1 hw) (O.mul_nonneg _ _ hw hw)))) (c 9))
  have a5 := O.mul_nonneg _ _ (c 40) (VHPart.le_sub K O _ _ hA2)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 20) _ (B2Box.pos_succ K O h1 h10 19)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ a1 a2) a3) a4) a5)
    (R2aAbs.leq K O _ _ ?_)
  unfold cN
  ring_z

include h1 h10 in
/-- **the start values and the size of c(0) in the box r' + 5** -/
theorem start_box (F : OField.OF K O) (Q r s w : R) (C : Cx K O Q r s w) (r' : Nat) (W : Wd K O Q s w r') (D : R)
    (hD0 : O.le (K.mul (cN K 4) D) (K.mul (pwR K Q 3) w))
    (hD1 : O.le (K.mul (cN K 4) D) (K.mul (K.mul (pwR K Q 2) (K.mul (pwR K Q 2) (pwR K Q 2))) w)) (hD : O.le K.zero D) :
    O.le (hs K Q D 0) (TT K Q (cc K Q (r' + 1 + 4)) 0) ∧ O.le (hs K Q D 1) (TT K Q (cc K Q (r' + 1 + 4)) 1)
    ∧ O.le (K.mul (K.mul (K.add K.one (K.neg Q)) w) (cc K Q (r' + 1 + 4) 0)) (cN K 4) := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  obtain ⟨η, hη, hA, hA1, hV⟩ := wnd K O h1 h10 F Q r s w C r' W
  have b := flat K O h1 h10 Q r s w η C r' W hη hA hA1
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have e0 := VBoxRec.e0 K Q (r' + 1 + 3)
  have e1 := VBoxRec.e1 K Q (r' + 1 + 3)
  have er := VBoxRec.rec K Q (r' + 1 + 4) 0 (Nat.le_trans (by decide) (Nat.le_add_left 4 (r' + 1)))
  have hη' := R2aAbs.leq K O _ _ hη
  have t0 := tt0_ge K O h1 h10 Q w _ _ η (gg K Q (r' + 1 + 4)) (cc K Q (r' + 1 + 4)) C.hQ hz hwp.1 hw1 hA.1 hV hη' b0.1 b1.2 e0 e1
  have t1 := tt1_ge K O h1 h10 Q w _ _ η (gg K Q (r' + 1 + 4)) (cc K Q (r' + 1 + 4)) C.hQ hz hwp.1 hw1 C.hw9 hA.1 hV hη' b0.2 b1.1 b2.2 e0 e1 er
  have ub := th3_ub K O h1 Q C.hQ hQ1 (2 * (r' + 1) + 1)
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have p2 := ThetaDup5.pw_nn K O Q C.hQ h1 2
  have p3 := ThetaDup5.pw_nn K O Q C.hQ h1 3
  have q2 := VHPart.le_sub K O _ _ (Tail.pw_le_one K O h1 Q C.hQ hQ1 2)
  have a1 := VHPart.le_sub K O _ _ hA1
  refine ⟨?_, ?_, ?_⟩
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 4) _ (B2Box.pos_succ K O h1 h10 3)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ t0)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) p3) hwp.1) a1)) (O.mul_nonneg _ _ (c 2) (VHPart.le_sub K O _ _ hD0)))
      (R2aAbs.leq K O _ _ ?_)
    show _ = K.mul (cN K 4) (K.add (TT K Q (cc K Q (r' + 1 + 4)) 0) (K.neg (K.mul D (K.mul (cN K 2) K.one))))
    generalize TT K Q (cc K Q (r' + 1 + 4)) 0 = T
    generalize pwR K Q 3 = q
    generalize ThetaBound3.th3 K Q (2 * (r' + 1) + 1) = A
    unfold cN
    ring_z
  · have z6 := O.mul_nonneg _ _ p2 (O.mul_nonneg _ _ p2 p2)
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ t1)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ z6 hwp.1) a1)) (VHPart.le_sub K O _ _ hD1))
      (HeatGoodL.add_nn K O _ _ hD (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 3) hD) q2))) ?_
    show _ = K.add (TT K Q (cc K Q (r' + 1 + 4)) 1) (K.neg (K.mul D (K.mul (cN K 3) (pwR K Q 2))))
    generalize TT K Q (cc K Q (r' + 1 + 4)) 1 = T
    generalize pwR K Q 2 = q
    generalize ThetaBound3.th3 K Q (2 * (r' + 1) + 1) = A
    unfold cN
    ring_z
  · rw [e0]
    refine c0_abs K O h1 h10 _ w _ _ η _ (VHPart.le_sub K O _ _ hQ1) hwp.1 hw1 hA.1 ?_ hV hη' b0.2
    have t2 : O.le K.zero (AltDiff.two K) := HeatGoodL.add_nn K O _ _ h1 h1
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ub)
      (O.mul_nonneg _ _ t2 (ThetaDup5.pw_nn K O Q C.hQ h1 (2 * (r' + 1) + 1 + 1)))) (VHPart.le_sub K O _ _ hQ1)) ?_
    generalize ThetaBound3.th3 K Q (2 * (r' + 1) + 1) = A
    generalize pwR K Q (2 * (r' + 1) + 1 + 1) = q
    generalize AltDiff.two K = t
    unfold cN
    ring_z

include h1 h10 in
theorem cn_ub (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (c : Nat → R) (hc : ∀ n, O.le K.zero (c n))
    (ht : ∀ n, O.le K.zero (TT K Q c n)) : ∀ n, O.le (c n) (K.mul (cN K (n + 1)) (c 0))
  | 0 => R2aAbs.leq K O _ _ (by
    show c 0 = K.mul (K.add K.one K.zero) (c 0)
    lib_ring)
  | n + 1 => by
    have ih := cn_ub Q hQ hQ1 c hc ht n
    have cc2 := B2Box.cN_nn K O h1 (n + 2)
    have q := VHPart.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ hQ1 (2 * n + 3))
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K (n + 1)) _ (B2Box.pos_succ K O h1 h10 n)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (ht n) (O.mul_nonneg _ _ (O.mul_nonneg _ _ cc2 (hc n)) q))
      (O.mul_nonneg _ _ cc2 (VHPart.le_sub K O _ _ ih))) (R2aAbs.leq K O _ _ ?_)
    unfold TT
    show _ = K.mul (cN K (n + 1)) (K.add (K.mul (cN K (n + 2)) (c 0)) (K.neg (c (n + 1))))
    lib_ring

/-! ## a lower bound, uniform in the length -/

theorem first_le (f : Nat → R) : ∀ n, (∀ j, j < n + 1 → O.le K.zero (f j)) → O.le (f 0) (QBinom.sumN K f (n + 1))
  | 0, _ => R2aAbs.leq K O _ _ (by
    show f 0 = K.add K.zero (f 0)
    lib_ring)
  | n + 1, h => by
    have ih := first_le f n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have s := O.add_le_add _ _ _ _ ih (h (n + 1) (Nat.lt_succ_self _))
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) s

include h1 h10 in
theorem cc_low (Q : R) (hQ : YMChain.Pos K O Q) (n : Nat) : ∃ e, YMChain.Pos K O e ∧ ∀ L, n + 1 ≤ L → O.le e (cc K Q L n) := by
  have p4 := B2Box.pos_succ K O h1 h10 3
  have one4 : ∀ x : R, O.le K.zero x → O.le x (VBoxRec.four K x) := fun x hx =>
    lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hx) (by unfold VBoxRec.four cN; ring_z)
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    refine ⟨wgt K Q (2 * p + 2 + 2 * 0) (2 * 0), ?_, fun L hL => ?_⟩
    · have a := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 ((2 * p + 1) * (2 * p + 2) + (2 * p + 1)))
        (VLrSeq.pos_pwR K O h1 h10 Q hQ ((2 * p + 2) * (2 * p + 2) + 0 * 0))
      have e : wgt K Q (2 * p + 2 + 2 * 0) (2 * 0) = K.mul (cN K ((2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1)) (pwR K Q ((2 * p + 2) * (2 * p + 2) + 0 * 0)) := by
        show K.mul (K.add (cN K ((2 * p + 2) * (2 * p + 2))) (K.neg K.zero)) (pwR K Q ((2 * p + 2) * (2 * p + 2) + 0 * 0)) = _
        rw [show (2 * p + 2) * (2 * p + 2) = (2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1 by lib_nat]
        lib_ring
      rw [e]
      exact a
    · obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + t = (p + t + 1) + (p + 0) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQ.1 _ _
          (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc)) (by
            rw [show 2 * p + 2 + 2 * t = 2 * p + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) p nn
      have b := first_le K O (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * 0)) (p + t) (fun t _ => wgt_nn K O h1 Q hQ.1 _ _ (Nat.zero_le _))
      rw [← hd] at b
      rw [cc_even]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ b (O.le_trans _ _ _ a (one4 _ n0))
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    refine ⟨wgt K Q (2 * p + 3 + 2 * 0) (2 * 0 + 1), ?_, fun L hL => ?_⟩
    · have a := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (4 * (p * p) + 12 * p + 7))
        (VLrSeq.pos_pwR K O h1 h10 Q hQ ((2 * p + 3) * (2 * p + 3) + 1 * 1))
      have e : wgt K Q (2 * p + 3 + 2 * 0) (2 * 0 + 1) = K.mul (cN K (4 * (p * p) + 12 * p + 7 + 1)) (pwR K Q ((2 * p + 3) * (2 * p + 3) + 1 * 1)) := by
        show K.mul (K.add (cN K ((2 * p + 3) * (2 * p + 3))) (K.neg (cN K 1))) (pwR K Q ((2 * p + 3) * (2 * p + 3) + 1 * 1)) = _
        rw [show cN K ((2 * p + 3) * (2 * p + 3)) = K.add (cN K (4 * (p * p) + 12 * p + 7 + 1)) (cN K 1) by
          rw [← SU2Char.cN_add K, show (2 * p + 3) * (2 * p + 3) = 4 * (p * p) + 12 * p + 7 + 1 + 1 by lib_nat]]
        generalize cN K (4 * (p * p) + 12 * p + 7 + 1) = u
        generalize cN K 1 = v
        lib_ring
      rw [e]
      exact a
    · obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0 + 1) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + 1 + t = (p + t + 1) + (p + 0 + 1) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQ.1 _ _
          (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc))) (by
            rw [show 2 * p + 3 + 2 * t = 2 * p + 1 + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) p nn
      have wn : ∀ t, O.le K.zero (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) := fun t => wgt_nn K O h1 Q hQ.1 _ _ (by
        rw [show 2 * p + 3 + 2 * t = 2 * 0 + 1 + (2 * p + 2 + 2 * t) by lib_nat]
        exact Nat.le_add_right _ _)
      have b := first_le K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (p + t) (fun t _ => wn t)
      rw [← hd] at b
      have s0 := HeatLRPair.sumN_nn_lt K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) (fun t _ => wn t)
      have dbl : O.le (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (HeatCg.mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) := by
        refine lby K O _ _ _ s0 ?_
        show _ = K.add (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) (K.neg _)
        generalize QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) = x
        lib_ring
      rw [cc_odd]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ b (O.le_trans _ _ _ dbl (O.le_trans _ _ _ a (one4 _ n0)))

/-! ## the margin below the crossover -/

include h1 h10 in
theorem end_box (Q μ D e : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (n M : Nat) (hμ : O.le K.zero μ)
    (hμu : O.le μ (K.add K.one (K.neg Q))) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))))
    (hD : O.le K.zero D) (hDe : O.le (K.mul (cN K 4) D) (K.mul (K.mul μ (pwR K Q 3)) e)) (he : O.le e (cc K Q M n)) :
    O.le (hs K Q D n) (TT K Q (cc K Q M) n) := by
  have r := row_mu K O h1 h10 Q μ hQ.1 hQ1 hQ.2 n M hμ hμu hk
  have kpp := kp_pos K O h1 h10 Q hQ
  have r' := O.mul_le_mul_right _ _ _ r kpp.1
  have g := end_ge K O Q μ (cc K Q M) n (by
    rw [cc_hc, cc_hc]
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ r' (R2aAbs.leq K O _ _ ?_))
    · unfold HeatHalfMu.bm
      lib_ring
    · lib_ring)
  have m1 : O.le μ K.one := O.le_trans _ _ _ hμu (lby K O _ _ _ hQ.1 (by lib_ring))
  have pm : YMChain.Pos K O (K.add K.one μ) := ⟨HeatGoodL.add_nn K O _ _ h1 hμ, by
    rw [show K.add K.one μ = K.add μ K.one by lib_ring]
    exact DiagRho.add_ne K O _ _ hμ h1 h10⟩
  have q3 := ThetaDup5.pw_nn K O Q hQ.1 h1 3
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have hf := O.mul_nonneg _ _ (c (n + 2)) (ThetaDup5.pw_nn K O Q hQ.1 h1 (2 * n))
  have b := O.mul_nonneg _ _ hf (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ hμ q3) (VHPart.le_sub K O _ _ he)) (VHPart.le_sub K O _ _ hDe))
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 2) hD) (O.mul_nonneg _ _ hD (VHPart.le_sub K O _ _ m1))))
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pm
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ g) b) (R2aAbs.leq K O _ _ ?_)
  unfold hs
  rw [GKS.pwR_add K Q (2 * n) 3]
  generalize TT K Q (cc K Q M) n = T
  generalize cc K Q M n = x
  generalize cN K (n + 2) = a
  generalize pwR K Q (2 * n) = u
  generalize pwR K Q 3 = v
  unfold cN
  ring_z

section box
variable (F : OField.OF K O) (Q r s w : R) (C : Cx K O Q r s w) (R0 : Nat) (W : ∀ r', R0 ≤ r' → Wd K O Q s w r')

include h1 h10 F C W in
/-- **the margin for n ≤ k + 1 in every large box** (the argument of VLrBoxT.box_tt with strict ends) -/
theorem box_margin (k : Nat) (hk1 : O.le (K.mul (cN K k) (K.add K.one (K.neg Q))) K.one)
    (hk2 : O.le K.one (K.mul (cN K (k + 1)) (K.add K.one (K.neg Q)))) (D : R) (L : Nat) (hL : k + 7 + R0 ≤ L)
    (hS0 : O.le (hs K Q D 0) (TT K Q (cc K Q L) 0)) (hS1 : O.le (hs K Q D 1) (TT K Q (cc K Q L) 1))
    (hE : ∀ m, (m = k + 2 ∨ m = k + 3) → O.le (hs K Q D m) (TT K Q (cc K Q L) m)) (n : Nat) (hn : n ≤ k + 1) :
    O.le (hs K Q D n) (TT K Q (cc K Q L) n) := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  have r0 : O.le K.zero r := by rw [C.hrs]; exact HeatGoodL.add_nn K O _ _ h1 C.hs.1
  have d0 := VHPart.le_sub K O _ _ hQ1
  have hQp : YMChain.Pos K O Q := ⟨C.hQ, fun e => h10 (by
    have t := C.hr
    rw [e] at t
    rw [← t]
    lib_ring)⟩
  have low : ∀ m, m + 1 ≤ k → O.le (K.mul (cN K m) s) K.one := fun m hm => by
    have a := VLrBoxT.s_up K O Q r s (cN K (m + 1)) C.hr C.hrs r0
      (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hm) d0) hk1)
    refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
    show K.add (K.add K.one s) (K.neg (K.mul (K.add K.one (cN K m)) s)) = _
    lib_ring
  have key : ∀ n0 : Nat, (n0 = 0 ∨ n0 = 1) → ∀ i, n0 + 2 * i ≤ k + 1 → O.le (hs K Q D (n0 + 2 * i)) (TT K Q (cc K Q L) (n0 + 2 * i)) := by
    intro n0 h0 i hi
    obtain ⟨M, hM⟩ := VLrBoxT.par k n0 h0
    have hle : n0 + 2 * M ≤ k + 1 := by
      cases hM with
      | inl e => rw [e]; exact Nat.le_succ k
      | inr e => rw [e]; exact Nat.le_refl _
    have hge : k ≤ n0 + 2 * M := by
      cases hM with
      | inl e => rw [e]; exact Nat.le_refl _
      | inr e => rw [e]; exact Nat.le_succ k
    have hiM : i ≤ M := by
      cases Nat.lt_or_ge M i with
      | inr h => exact h
      | inl h =>
        have a : n0 + 2 * (M + 1) ≤ n0 + 2 * i := Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) h) n0
        have b : k + 2 ≤ k + 1 := Nat.le_trans (Nat.add_le_add_right hge 2) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat)) a) hi)
        exact absurd b (Nat.not_succ_le_self (k + 1))
    have hL6 : k + 1 + 6 + R0 ≤ L := by
      rw [show k + 1 + 6 + R0 = k + 7 + R0 by lib_nat]; exact hL
    obtain ⟨t, ht⟩ := VQChunk.le_ex hL
    have hLb : L = k + 2 + R0 + t + 1 + 4 := by rw [ht]; lib_nat
    have bs := base K O h1 h10 F Q r s w C (k + 2 + R0 + t)
      (W _ (Nat.le_trans (Nat.le_add_left R0 (k + 2)) (Nat.le_add_right _ t)))
    rw [← hLb] at bs
    have ht0 : O.le (hs K Q D n0) (TT K Q (cc K Q L) n0) := by
      cases h0 with
      | inl e => rw [e]; exact hS0
      | inr e => rw [e]; exact hS1
    have hs0 : O.le K.zero (II K Q (gg K Q L) (cc K Q L) n0) := by
      cases h0 with
      | inl e => rw [e]; exact bs.2.1
      | inr e => rw [e]; exact bs.2.2
    have elo : O.le K.one (K.mul (cN K (n0 + 2 * M)) s) := by
      have a := VLrBoxT.s_lo K O Q r s (cN K (k + 1)) C.hr C.hrs r0 hk2
      have b : O.le K.one (K.mul (cN K k) s) := by
        refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
        show K.add (K.mul (K.add K.one (cN K k)) s) (K.neg (K.add K.one s)) = _
        lib_ring
      exact O.le_trans _ _ _ b (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hge) C.hs.1)
    have ehi : O.le (K.mul (cN K (n0 + 2 * M)) s) (K.add K.one (K.mul (cN K 2) s)) := by
      have a := VLrBoxT.s_up K O Q r s (cN K k) C.hr C.hrs r0 hk1
      have b : O.le (K.mul (cN K (k + 1)) s) (K.add K.one (K.mul (cN K 2) s)) := by
        refine lby K O _ _ _ (VHPart.le_sub K O _ _ a) ?_
        show _ = K.add (K.add K.one (K.mul (K.add K.one (K.add K.one K.zero)) s)) (K.neg (K.mul (K.add K.one (cN K k)) s))
        lib_ring
      exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hle) C.hs.1) b
    have hLe : n0 + 2 * M + 6 + R0 ≤ L :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hle 6) R0) hL6
    have hsM := VLrBoxT.end_at K O h1 h10 F Q r s w C R0 W (n0 + 2 * M) L elo ehi hLe
    have stp : ∀ a b, a + b ≤ M → n0 + 2 * a + 2 * b ≤ k + 1 := fun a b hab => by
      rw [show n0 + 2 * a + 2 * b = n0 + 2 * (a + b) by lib_nat]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) hab) n0) hle
    have rc : ∀ m, m ≤ k + 1 → Rec K Q (gg K Q L) (cc K Q L) m ∧ Rec K Q (gg K Q L) (cc K Q L) (m + 1) := by
      intro m hm
      have L3 : m + 1 + 2 ≤ L := by
        refine Nat.le_trans (Nat.add_le_add_right hm 3) (Nat.le_trans ?_ hL)
        rw [show k + 7 + R0 = k + 1 + 3 + (3 + R0) by lib_nat]
        exact Nat.le_add_right _ _
      exact ⟨VBoxRec.rec K Q L _ (Nat.le_trans (Nat.le_succ _) L3), VBoxRec.rec K Q L _ L3⟩
    have hr : ∀ j, j < M → Rec K Q (gg K Q L) (cc K Q L) (n0 + 2 * j) ∧ Rec K Q (gg K Q L) (cc K Q L) (n0 + 2 * j + 1) := fun j hj =>
      rc _ (stp j 0 (Nat.le_of_lt hj))
    have hD : ∀ j, j + 1 < M → O.le K.zero (VLrConc.DD K Q (gg K Q L) w (n0 + 2 * j)) := by
      intro j hj
      have a := stp j 2 hj
      have a1 : n0 + 2 * j + 1 ≤ k := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_succ_le_succ a)
      refine VLrBoxT.conc_at K O h1 h10 F Q r s w C R0 W (n0 + 2 * j) L (low _ a1) ?_
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (Nat.le_succ _) a1) 6) R0) (Nat.le_trans ?_ hL)
      exact Nat.add_le_add_right (Nat.le_succ (k + 6)) R0
    have rM := rc _ hle
    have htM := back_step K O h1 h10 Q D hQp (gg K Q L) (cc K Q L) (n0 + 2 * M) rM.1 rM.2 hsM (hE _ (by
      cases hM with
      | inl e => exact Or.inl (by rw [e])
      | inr e => exact Or.inr (by rw [e])))
    exact tt_margin K O h1 h10 F Q w D hQp hQ1 (gg K Q L) (cc K Q L) n0 M hr hD ht0 hs0 htM hsM i hiM
  cases halves n with
  | inl h =>
    obtain ⟨i, hi⟩ := h
    have a := key 0 (Or.inl rfl) i (by rw [Nat.zero_add, ← hi]; exact hn)
    rw [Nat.zero_add] at a
    rw [hi]; exact a
  | inr h =>
    obtain ⟨i, hi⟩ := h
    have a := key 1 (Or.inr rfl) i (by rw [Nat.add_comm 1 (2 * i), ← hi]; exact hn)
    rw [Nat.add_comm 1 (2 * i)] at a
    rw [hi]; exact a

end box

/-! ## the rows with the gain -/

theorem wt_le : ∀ L n, wt L n ≤ 2 * L + 3
  | 0, 0 => Nat.le_refl _
  | 0, _ + 1 => Nat.le_refl _
  | L + 1, 0 => Nat.le_add_left 3 (2 * (L + 1))
  | L + 1, n + 1 => by
    show wt L n + 2 ≤ 2 * (L + 1) + 3
    rw [show 2 * (L + 1) + 3 = 2 * L + 3 + 2 by lib_nat]
    exact Nat.add_le_add_right (wt_le L n) 2

include h1 h10 in
theorem row_low (Q η D ε X : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (L M n : Nat) (hε : O.le K.zero ε)
    (hη : O.le (K.add K.one (K.neg ε)) (pwR K η (wt L n))) (hX : O.le (cc K Q M n) X) (hD : O.le (K.mul ε X) D)
    (hc0 : O.le K.zero (cc K Q M n)) (ht : O.le (hs K Q D n) (TT K Q (cc K Q M) n)) : Row K O Q η L M n := by
  have kpp := kp_pos K O h1 h10 Q hQ
  have q3 := ThetaDup5.pw_nn K O Q hQ.1 h1 3
  have q3' := VHPart.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ.1 hQ1 3)
  have hf := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 2)) (ThetaDup5.pw_nn K O Q hQ.1 h1 (2 * n))
  have b := O.mul_nonneg _ _ hf (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hD)
    (O.mul_nonneg _ _ hε (VHPart.le_sub K O _ _ hX))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hε hc0) q3'))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ q3 hc0) (VHPart.le_sub K O _ _ hη)))
  unfold Row
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ kpp
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ht) b) (R2aAbs.leq K O _ _ ?_)
  unfold hs TT
  rw [cc_hc, cc_hc, GKS.pwR_add K Q (2 * n) 3]
  generalize hc K Q M n = x
  generalize hc K Q M (n + 1) = y
  generalize kp K Q = κ
  generalize cN K (n + 2) = a
  generalize cN K (n + 1) = a'
  generalize pwR K Q (2 * n) = u
  generalize pwR K Q 3 = v
  generalize pwR K η (wt L n) = z
  lib_ring

include h1 h10 in
theorem row_mid (Q η μ : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (L M n : Nat) (hμ : O.le K.zero μ)
    (hμu : O.le μ (K.add K.one (K.neg Q))) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))))
    (hη : O.le K.one (K.mul (K.add K.one μ) (pwR K η (wt L n)))) (hη0 : O.le K.zero η)
    (hC : O.le K.zero (hc K Q M (n + 1))) : Row K O Q η L M n := by
  have r := row_mu K O h1 h10 Q μ hQ.1 hQ1 hQ.2 n M hμ hμu hk
  have a := O.mul_le_mul_right _ _ _ r (ThetaDup5.pw_nn K O η hη0 h1 (wt L n))
  have b := O.mul_le_mul_right _ _ _ hη (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (n + 1)) hC)
  unfold Row
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))))
  · lib_ring
  · unfold HeatHalfMu.bm
    lib_ring
  · lib_ring

/-! ## the choice of the constants -/

theorem pmin (a b : R) (ha : YMChain.Pos K O a) (hb : YMChain.Pos K O b) : ∃ x, YMChain.Pos K O x ∧ O.le x a ∧ O.le x b := by
  cases O.le_total a b with
  | inl h => exact ⟨a, ha, O.le_refl _, h⟩
  | inr h => exact ⟨b, hb, h, O.le_refl _⟩

include h10 in
theorem pdiv (F : OField.OF K O) (a b : R) (ha : YMChain.Pos K O a) (hb : YMChain.Pos K O b) :
    ∃ x, YMChain.Pos K O x ∧ K.mul b x = a := by
  refine ⟨K.mul a (F.inv b), B2Box.pos_mul K O _ _ ha ⟨F.inv_pos _ hb.1 hb.2, OField.inv_ne K O F _ hb.2 h10⟩, ?_⟩
  rw [show K.mul b (K.mul a (F.inv b)) = K.mul a (K.mul b (F.inv b)) by lib_ring, F.mul_inv b hb.2]
  lib_ring

include h1 h10 in
/-- **η with η^{2L+3} ≥ 1 − ε** -/
theorem eta_ex (F : OField.OF K O) (ε : R) (hε : YMChain.Pos K O ε) (h2 : O.le (K.mul (cN K 2) ε) K.one) (m : Nat) :
    ∃ η, O.le K.zero η ∧ η ≠ K.zero ∧ YMChain.Pos K O (K.add K.one (K.neg η)) ∧ O.le (K.add K.one (K.neg ε)) (pwR K η (m + 1)) := by
  obtain ⟨x, hx, ex⟩ := pdiv K O h10 F ε (cN K (m + 1)) hε (B2Box.pos_succ K O h1 h10 m)
  have xe : O.le x ε := by
    refine lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 m) hx.1) ?_
    rw [← ex, show cN K (m + 1) = K.add K.one (cN K m) from rfl]
    lib_ring
  have s := VHPart.le_sub K O _ _ h2
  have sx := VHPart.le_sub K O _ _ xe
  have g : O.le K.one (K.mul (cN K 2) (K.add K.one (K.neg x))) := by
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ s (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) sx)) ?_
    unfold cN
    ring_z
  have e0 : O.le K.zero (K.add K.one (K.neg x)) :=
    B2Box.nn_cancel K O (cN K 2) _ (B2Box.pos_succ K O h1 h10 1) (O.le_trans _ _ _ h1 g)
  have ex1 : K.add K.one (K.neg (K.add K.one (K.neg x))) = x := by lib_ring
  refine ⟨K.add K.one (K.neg x), e0, fun z => ?_, ?_, ?_⟩
  · rw [z] at g
    exact h10 (O.le_antisymm _ _ (O.le_trans _ _ _ g (R2aAbs.leq K O _ _ (by generalize cN K 2 = t; lib_ring))) h1)
  · rw [ex1]; exact hx
  · have le1 : O.le (K.add K.one (K.neg x)) K.one := lby K O _ _ _ hx.1 (by lib_ring)
    have b := Bern.bern_lo K O h1 _ e0 le1 (m + 1)
    rw [ex1, ex] at b
    exact b

include h1 h10 in
/-- **the strict gain of one heat-kernel product near 1** -/
theorem heat_half (F : OField.OF K O) (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg Q)))
    (h19 : O.le (cN K 19) (K.mul (cN K 20) Q)) :
    ∃ J, ∀ L, J ≤ L → ∃ η, O.le K.zero η ∧ η ≠ K.zero ∧ YMChain.Pos K O (K.add K.one (K.neg η)) ∧ HeatHalf K O F Q L η := by
  have hQ : YMChain.Pos K O Q := ⟨hQ0, hQn⟩
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have C := VLrClose.par_cx K O h1 h10 F Q hQ0 hQn hd h19
  obtain ⟨R0, W⟩ := VLrClose.wd_ev K O h1 h10 harch F Q hd _ _ _ C
  obtain ⟨N0, hN0⟩ := harch _ K.one hd.1 hd.2
  have hN' : O.le K.one (K.mul (cN K N0) (K.add K.one (K.neg Q))) := by
    cases O.le_total K.one (K.mul (cN K N0) (K.add K.one (K.neg Q))) with
    | inl a => exact a
    | inr a => exact absurd a hN0
  obtain ⟨k, k1, k2⟩ := VLrClose.cross K O h1 h10 _ N0 hN'
  have hwp := (ctx K O h1 h10 Q _ _ _ C).2.2.2.2.1
  generalize K.add (K.mul (F.inv Q) (F.inv Q)) (K.neg K.one) = w at C W hwp
  generalize K.add (F.inv Q) (K.neg K.one) = s at C W
  -- the factor 1 + μ
  obtain ⟨μ, hμ, eμ⟩ := pdiv K O h10 F _ (cN K (k + 3)) hd (B2Box.pos_succ K O h1 h10 (k + 2))
  have hμu : O.le μ (K.add K.one (K.neg Q)) := by
    refine lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (k + 2)) hμ.1) ?_
    rw [← eμ, show cN K (k + 3) = K.add K.one (cN K (k + 2)) from rfl]
    lib_ring
  have m1 : O.le μ K.one := O.le_trans _ _ _ hμu (lby K O _ _ _ hQ0 (by lib_ring))
  have hk3 : O.le K.one (K.mul (cN K (k + 3)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))) := by
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ k2) hd.1) ?_
    rw [show K.mul (cN K (k + 3)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))
      = K.add (K.mul (cN K (k + 3)) (K.add K.one (K.neg Q))) (K.neg (K.mul (cN K (k + 3)) μ)) by lib_ring, eμ,
      show cN K (k + 3) = K.add K.one (K.add K.one (cN K (k + 1))) from rfl]
    lib_ring
  have hkn : ∀ n, k + 2 ≤ n → O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))) := fun n hn =>
    O.le_trans _ _ _ hk3 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hn)) (VHPart.le_sub K O _ _ hμu))
  -- the margin D
  obtain ⟨e1, he1, E1⟩ := cc_low K O h1 h10 Q hQ (k + 2)
  obtain ⟨e2, he2, E2⟩ := cc_low K O h1 h10 Q hQ (k + 3)
  have pp := VLrSeq.pos_pwR K O h1 h10 Q hQ
  obtain ⟨x1, hx1, a1, a2⟩ := pmin K O _ _ (B2Box.pos_mul K O _ _ (pp 3) hwp)
    (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (pp 2) (B2Box.pos_mul K O _ _ (pp 2) (pp 2))) hwp)
  obtain ⟨x2, hx2, a3, a4⟩ := pmin K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hμ (pp 3)) he1)
    (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hμ (pp 3)) he2)
  obtain ⟨x3, hx3, a5, a6⟩ := pmin K O _ _ hx1 hx2
  obtain ⟨D, hD, eD⟩ := pdiv K O h10 F x3 (cN K 4) hx3 (B2Box.pos_succ K O h1 h10 3)
  -- the bound X of the coefficients and ε
  obtain ⟨B, hB, eB⟩ := pdiv K O h10 F (cN K 4) _ (B2Box.pos_succ K O h1 h10 3) (B2Box.pos_mul K O _ _ hd hwp)
  have hX : YMChain.Pos K O (K.mul (cN K (k + 2)) B) := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (k + 1)) hB
  obtain ⟨y1, hy1, ey1⟩ := pdiv K O h10 F μ (cN K 2) hμ (B2Box.pos_succ K O h1 h10 1)
  obtain ⟨y2, hy2, ey2⟩ := pdiv K O h10 F D _ hD hX
  obtain ⟨ε, hε, b1, b2⟩ := pmin K O _ _ hy1 hy2
  have ε2 : O.le (K.mul (cN K 2) ε) μ := by
    rw [← ey1]
    exact N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 2) b1
  have εX : O.le (K.mul ε (K.mul (cN K (k + 2)) B)) D := by
    refine O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ b2 hX.1) (R2aAbs.leq K O _ _ ?_)
    rw [← ey2]
    lib_ring
  refine ⟨k + 7 + R0, fun L hL => ?_⟩
  obtain ⟨η, h0, hn0, hl1, hη⟩ := eta_ex K O h1 h10 F ε hε (O.le_trans _ _ _ ε2 m1) (2 * L + 2)
  have ηle : O.le η K.one := VThetaLo.le_of_sub_nn K O _ _ hl1.1
  have ηw : ∀ n, O.le (K.add K.one (K.neg ε)) (pwR K η (wt L n)) := fun n =>
    O.le_trans _ _ _ hη (ConeBound.pw_anti K O h1 η h0 ηle _ _ (wt_le L n))
  have g1 : O.le K.one (K.mul (K.add K.one μ) (K.add K.one (K.neg ε))) := by
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ε2) (O.mul_nonneg _ _ hε.1 (VHPart.le_sub K O _ _ m1))) ?_
    unfold cN
    ring_z
  have pm := HeatGoodL.add_nn K O _ _ h1 hμ.1
  have hg : ∀ n, O.le K.one (K.mul (K.add K.one μ) (pwR K η (wt L n))) := fun n =>
    O.le_trans _ _ _ g1 (N0CellC.mul_le_l K O _ _ _ pm (ηw n))
  have kL : k + 2 ≤ L := Nat.le_trans (by
    rw [show k + 7 + R0 = k + 2 + (5 + R0) by lib_nat]
    exact Nat.le_add_right _ _) hL
  have hdd : YMChain.Pos K O (K.add K.one (K.neg (K.mul Q Q))) := by
    have e : K.add K.one (K.neg (K.mul Q Q)) = K.add (K.mul Q (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q)) := by lib_ring
    rw [e]
    exact ⟨HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hQ0 hd.1) hd.1, DiagRho.add_ne K O _ _ (O.mul_nonneg _ _ hQ0 hd.1) hd.1 hd.2⟩
  refine ⟨η, h0, hn0, hl1, ?_⟩
  refine heat_join K O F h1 h10 Q η μ L hQ0 hQn hQ1 hdd h0 hn0 ηle hμ.1 hμu (hkn L kL)
    (O.le_trans _ _ _ g1 (N0CellC.mul_le_l K O _ _ _ pm hη)) ?_
  intro N hLN _ n _
  have hM : k + 7 + R0 ≤ N + 3 := Nat.le_trans hL (Nat.le_trans hLN (Nat.le_add_right N 3))
  have cnn := cc_nn K O h1 Q hQ0 (N + 3)
  cases Nat.lt_or_ge n (k + 2) with
  | inr hn =>
    refine row_mid K O h1 h10 Q η μ hQ hQ1 L (N + 3) n hμ.1 hμu (hkn n hn) (hg n) h0 ?_
    have t := cnn (n + 1)
    rw [cc_hc] at t
    exact B2Box.nn_cancel K O _ _ (kp_pos K O h1 h10 Q hQ) t
  | inl hn =>
    have hn1 : n ≤ k + 1 := Nat.le_of_lt_succ hn
    obtain ⟨t, ht⟩ := VQChunk.le_ex hM
    have hLb : N + 3 = k + 2 + R0 + t + 1 + 4 := by rw [ht]; lib_nat
    have D4 : ∀ z, O.le x3 z → O.le (K.mul (cN K 4) D) z := fun z hz => by rw [eD]; exact hz
    have st := start_box K O h1 h10 F Q _ s w C (k + 2 + R0 + t) (W _ (Nat.le_trans (Nat.le_add_left R0 (k + 2)) (Nat.le_add_right _ t))) D
      (D4 _ (O.le_trans _ _ _ a5 a1)) (D4 _ (O.le_trans _ _ _ a5 a2)) hD.1
    rw [← hLb] at st
    have k4 : k + 3 + 1 ≤ N + 3 := Nat.le_trans (by
      rw [show k + 7 + R0 = k + 3 + 1 + (3 + R0) by lib_nat]
      exact Nat.le_add_right _ _) hM
    have hE : ∀ m, (m = k + 2 ∨ m = k + 3) → O.le (hs K Q D m) (TT K Q (cc K Q (N + 3)) m) := by
      intro m hm
      cases hm with
      | inl e =>
        subst e
        exact end_box K O h1 h10 Q μ D e1 hQ hQ1 (k + 2) (N + 3) hμ.1 hμu (hkn _ (Nat.le_refl _)) hD.1
          (D4 _ (O.le_trans _ _ _ a6 a3)) (E1 _ (Nat.le_trans (Nat.le_succ _) k4))
      | inr e =>
        subst e
        exact end_box K O h1 h10 Q μ D e2 hQ hQ1 (k + 3) (N + 3) hμ.1 hμu (hkn _ (Nat.le_succ _)) hD.1
          (D4 _ (O.le_trans _ _ _ a6 a4)) (E2 _ k4)
    have mg := box_margin K O h1 h10 F Q _ s w C R0 W k k1 k2 D (N + 3) hM st.1 st.2.1 hE n hn1
    have tt := VLrBoxT.box_tt K O h1 h10 F Q _ s w C R0 W k k1 k2 (N + 3) hM
    have ub := cn_ub K O h1 h10 Q hQ0 hQ1 (cc K Q (N + 3)) cnn tt n
    have c0B : O.le (cc K Q (N + 3) 0) B := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ hd hwp)
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ st.2.2) (R2aAbs.leq K O _ _ ?_)
      rw [← eB]
      lib_ring
    have cX : O.le (cc K Q (N + 3) n) (K.mul (cN K (k + 2)) B) :=
      O.le_trans _ _ _ ub (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hn1)) (cnn 0))
        (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 (k + 2)) c0B))
    exact row_low K O h1 h10 Q η D ε _ hQ hQ1 L (N + 3) n hε.1 (ηw n) cX εX (cnn n) mg

end HeatLowPf

#print axioms HeatLowPf.cc_hc
#print axioms HeatLowPf.kp_pos
#print axioms HeatLowPf.th3_ub
#print axioms HeatLowPf.c0_abs
#print axioms HeatLowPf.start_box
#print axioms HeatLowPf.cn_ub
#print axioms HeatLowPf.first_le
#print axioms HeatLowPf.cc_low
#print axioms HeatLowPf.end_box
#print axioms HeatLowPf.box_margin
#print axioms HeatLowPf.wt_le
#print axioms HeatLowPf.row_low
#print axioms HeatLowPf.row_mid
#print axioms HeatLowPf.pmin
#print axioms HeatLowPf.pdiv
#print axioms HeatLowPf.eta_ex
#print axioms HeatLowPf.heat_half
