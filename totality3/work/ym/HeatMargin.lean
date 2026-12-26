/-
  ym/HeatMargin — T45, MK-dec step M7c: a strict form of the one-sign-change argument for the heat-lr recursion.
  The homogeneous recursion (n+2) h(n+2) = (n+4) Q⁴ h(n) of VLrRec.t_step has the solution h(n) = (n+2) Q^{2n}, so
  TT − D·h obeys the recursion of TT and strictness is only needed at the two ends.
    hs_step     the homogeneous solution
    tt_margin   TT(n₀+2i) ≥ D (n₀+2i+2) Q^{2(n₀+2i)} for i ≤ M from the same bound at i = 0 and i = M
    back_step   II(n) ≤ 0 and the bound at n + 2 give the bound at n
    start0      4 E ≥ w A     for E = G0 − (1+w) G1                          (TT(0) = 2 Q³ E)
    start1      E ≥ w A       for E = 6 G1 − 2(1+w)³ G0 − 4(1+w) G2           (TT(1) = Q⁶ E)
    tt0_ge, tt1_ge   the two start values of TT for the coefficients c
    end_ge      a row with the factor 1 + μ gives (1 + μ) TT(n) ≥ μ (n+2) Q^{2n+3} c(n)
  Lean 4 core only, no axioms.
-/
import ym.VLrSeq
import ym.VLrBaseB

namespace HeatMargin

open YMChain LinkIntegral SU2Char VLrRec VLrConc VLrSeq

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- D·(n+2)·Q^{2n} -/
def hs (Q D : R) (n : Nat) : R := K.mul D (K.mul (cN K (n + 2)) (pwR K Q (2 * n)))

theorem hs_step (Q D : R) (n : Nat) :
    K.mul (cN K (n + 2)) (hs K Q D (n + 2)) = K.mul (K.mul (cN K (n + 4)) (pwR K Q 4)) (hs K Q D n) := by
  unfold hs
  rw [show 2 * (n + 2) = 2 * n + 4 by lib_nat, GKS.pwR_add K Q (2 * n) 4, show n + 2 + 2 = n + 4 from rfl]
  generalize cN K (n + 2) = a
  generalize cN K (n + 4) = b
  generalize pwR K Q (2 * n) = u
  generalize pwR K Q 4 = v
  lib_ring

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **TT − D·h ≥ 0 between two strict ends** -/
theorem tt_margin (F : OField.OF K O) (Q w D : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (G c : Nat → R) (n0 M : Nat)
    (hr : ∀ i, i < M → Rec K Q G c (n0 + 2 * i) ∧ Rec K Q G c (n0 + 2 * i + 1))
    (hD : ∀ i, i + 1 < M → O.le K.zero (DD K Q G w (n0 + 2 * i)))
    (ht0 : O.le (hs K Q D n0) (TT K Q c n0)) (hs0 : O.le K.zero (II K Q G c n0))
    (htM : O.le (hs K Q D (n0 + 2 * M)) (TT K Q c (n0 + 2 * M))) (hsM : O.le (II K Q G c (n0 + 2 * M)) K.zero) :
    ∀ i, i ≤ M → O.le (hs K Q D (n0 + 2 * i)) (TT K Q c (n0 + 2 * i)) := by
  have e1 : ∀ i, n0 + 2 * (i + 1) = n0 + 2 * i + 2 := fun i => by lib_nat
  have e2 : ∀ i, n0 + 2 * (i + 2) = n0 + 2 * i + 4 := fun i => by lib_nat
  have H : VOneCutB.Seq K O (fun i => K.add (TT K Q c (n0 + 2 * i)) (K.neg (hs K Q D (n0 + 2 * i)))) (fun i => II K Q G c (n0 + 2 * i))
      (fun i => K.mul (J1 K Q G (n0 + 2 * i)) (F.inv (Wn K (n0 + 2 * i))))
      (fun i => cN K (n0 + 2 * i + 2)) (fun i => K.mul (cN K (n0 + 2 * i + 4)) (pwR K Q 4))
      (fun i => KK K Q (n0 + 2 * i)) (fun i => KK K Q (n0 + 2 * i + 2))
      (fun i => K.mul (K.mul (cN K 2) (pwR K Q ((n0 + 2 * i + 3) * (n0 + 2 * i + 3)))) (K.mul (cN K (n0 + 2 * i + 4)) (Wn K (n0 + 2 * i)))) M := by
    refine ⟨fun i => B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 1),
      fun i => B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 3)) (pos_pwR K O h1 h10 Q hQ 4),
      fun i => kk_pos K O h1 h10 Q hQ.1 hQ1 _, fun i => kk_pos K O h1 h10 Q hQ.1 hQ1 _,
      fun i => B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 1) (pos_pwR K O h1 h10 Q hQ _))
        (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (n0 + 2 * i + 3)) (w_pos K O h1 h10 _)),
      ?_, ?_, ?_, hsM, VHPart.le_sub K O _ _ ht0, hs0, VHPart.le_sub K O _ _ htM⟩
    · intro i hi
      have t := t_step K Q G c (n0 + 2 * i) (hr i hi).1 (hr i hi).2
      have u := hs_step K Q D (n0 + 2 * i)
      show K.mul (cN K (n0 + 2 * i + 2)) (K.add (TT K Q c (n0 + 2 * (i + 1))) (K.neg (hs K Q D (n0 + 2 * (i + 1)))))
        = K.add (K.mul (K.mul (cN K (n0 + 2 * i + 4)) (pwR K Q 4)) (K.add (TT K Q c (n0 + 2 * i)) (K.neg (hs K Q D (n0 + 2 * i))))) (II K Q G c (n0 + 2 * i))
      rw [e1 i, show ∀ a x y : R, K.mul a (K.add x (K.neg y)) = K.add (K.mul a x) (K.neg (K.mul a y)) from fun a x y => by lib_ring, t, u]
      lib_ring
    · intro i hi
      have t := i_step K Q G c (n0 + 2 * i) (hr i hi).2
      show K.mul (KK K Q (n0 + 2 * i)) (II K Q G c (n0 + 2 * (i + 1))) = _
      rw [e1 i, t, jj_eq]
      have iw := F.mul_inv _ (w_pos K O h1 h10 (n0 + 2 * i)).2
      generalize KK K Q (n0 + 2 * i + 2) = k
      generalize II K Q G c (n0 + 2 * i) = u
      generalize J1 K Q G (n0 + 2 * i) = j
      generalize pwR K Q ((n0 + 2 * i + 3) * (n0 + 2 * i + 3)) = z
      generalize cN K (n0 + 2 * i + 4) = a
      generalize F.inv (Wn K (n0 + 2 * i)) = v at iw ⊢
      generalize Wn K (n0 + 2 * i) = W at iw ⊢
      have e : K.mul (K.mul (K.mul (cN K 2) z) (K.mul a W)) (K.mul j v) = K.mul (K.mul (K.mul (cN K 2) z) (K.mul a j)) (K.mul W v) := by
        lib_ring
      rw [e, iw]
      lib_ring
    · intro i hi
      have c := cc_of K O h1 h10 F Q w G (n0 + 2 * i) (hD i hi)
      show O.le (K.add (K.mul (J1 K Q G (n0 + 2 * i)) (F.inv (Wn K (n0 + 2 * i)))) (K.mul (J1 K Q G (n0 + 2 * (i + 2))) (F.inv (Wn K (n0 + 2 * (i + 2))))))
        (K.add (K.mul (J1 K Q G (n0 + 2 * (i + 1))) (F.inv (Wn K (n0 + 2 * (i + 1))))) (K.mul (J1 K Q G (n0 + 2 * (i + 1))) (F.inv (Wn K (n0 + 2 * (i + 1))))))
      rw [e1 i, e2 i]
      exact c
  intro i hi
  exact VThetaLo.le_of_sub_nn K O _ _ (VOneCutB.all_nn K O H i hi)

include h1 h10 in
/-- **one step back from a strict end** -/
theorem back_step (Q D : R) (hQ : YMChain.Pos K O Q) (G c : Nat → R) (n : Nat) (r0 : Rec K Q G c n) (r1 : Rec K Q G c (n + 1))
    (hI : O.le (II K Q G c n) K.zero) (h : O.le (hs K Q D (n + 2)) (TT K Q c (n + 2))) : O.le (hs K Q D n) (TT K Q c n) := by
  have t := t_step K Q G c n r0 r1
  have u := hs_step K Q D n
  have pa := B2Box.pos_succ K O h1 h10 (n + 1)
  have pb := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (n + 3)) (pos_pwR K O h1 h10 Q hQ 4)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pb
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ pa.1 (VHPart.le_sub K O _ _ h)) (VHPart.le_sub K O _ _ hI))
    (R2aAbs.leq K O _ _ ?_)
  have e : K.mul (cN K (n + 2)) (K.add (TT K Q c (n + 2)) (K.neg (hs K Q D (n + 2))))
      = K.add (K.mul (cN K (n + 2)) (TT K Q c (n + 2))) (K.neg (K.mul (cN K (n + 2)) (hs K Q D (n + 2)))) := by lib_ring
  have e' : K.mul (cN K (n + 1 + 1)) (K.add (TT K Q c (n + 2)) (K.neg (hs K Q D (n + 2))))
      = K.add (K.add (K.mul (K.mul (cN K (n + 4)) (pwR K Q 4)) (TT K Q c n)) (II K Q G c n))
          (K.neg (K.mul (K.mul (cN K (n + 4)) (pwR K Q 4)) (hs K Q D n))) := by
    rw [← t, ← u]
    exact e
  rw [e']
  show _ = K.mul (K.mul (cN K (n + 4)) (pwR K Q 4)) (K.add (TT K Q c n) (K.neg (hs K Q D n)))
  generalize K.mul (cN K (n + 4)) (pwR K Q 4) = b
  generalize TT K Q c n = x
  generalize hs K Q D n = y
  generalize II K Q G c n = z
  lib_ring

include h1 in
theorem start0 (w A V η G0 G1 : R) (hw : O.le K.zero w) (hw1 : O.le w K.one) (hA : O.le K.zero A)
    (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A)) (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hl0 : O.le (K.add (K.add V (K.neg (K.mul (cN K 0) A))) (K.neg η)) G0)
    (hu1 : O.le G1 (K.add (K.add V (K.neg (K.mul (cN K 1) A))) η)) :
    O.le K.zero (K.add (K.mul (cN K 40) (K.add G0 (K.neg (K.mul (K.add K.one w) G1)))) (K.neg (K.mul (cN K 10) (K.mul w A)))) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have y := VHPart.le_sub K O _ _ hw1
  have w1 := HeatGoodL.add_nn K O _ _ h1 hw
  have a := O.mul_nonneg _ _ (c 40) (VHPart.le_sub K O _ _ hl0)
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 40) w1) (VHPart.le_sub K O _ _ hu1)
  have d := O.mul_nonneg _ _ (c 20) (VHPart.le_sub K O _ _ hV)
  have e := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 2) (HeatGoodL.add_nn K O _ _ (c 2) hw)) (VHPart.le_sub K O _ _ hη)
  have f := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA hw) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 4) y)
    (O.mul_nonneg _ _ (c 2) (O.mul_nonneg _ _ y w1))) (c 4))
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ a b) d) e) f)
    (R2aAbs.leq K O _ _ ?_)
  unfold cN
  ring_z

include h1 in
theorem start1 (w A V η G0 G1 G2 : R) (hw : O.le K.zero w) (hw1 : O.le w K.one) (hw9 : O.le (K.mul (cN K 9) w) K.one) (hA : O.le K.zero A)
    (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A)) (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hu0 : O.le G0 (K.add (K.add V (K.neg (K.mul (cN K 0) A))) η))
    (hl1 : O.le (K.add (K.add V (K.neg (K.mul (cN K 1) A))) (K.neg η)) G1)
    (hu2 : O.le G2 (K.add (K.add V (K.neg (K.mul (cN K 4) A))) η)) :
    O.le K.zero (K.add (K.mul (cN K 10) (K.add (K.add (K.mul (cN K 6) G1)
        (K.neg (K.mul (K.mul (cN K 2) (K.mul (K.add K.one w) (K.mul (K.add K.one w) (K.add K.one w)))) G0)))
        (K.neg (K.mul (K.mul (cN K 4) (K.add K.one w)) G2)))) (K.neg (K.mul (cN K 10) (K.mul w A)))) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have y := VHPart.le_sub K O _ _ hw1
  have u := VHPart.le_sub K O _ _ hw9
  have w1 := HeatGoodL.add_nn K O _ _ h1 hw
  have ww := O.mul_nonneg _ _ hw hw
  have wy := O.mul_nonneg _ _ hw y
  have s1 := O.mul_nonneg _ _ (c 60) (VHPart.le_sub K O _ _ hl1)
  have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 20) (O.mul_nonneg _ _ w1 (O.mul_nonneg _ _ w1 w1))) (VHPart.le_sub K O _ _ hu0)
  have s3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 40) w1) (VHPart.le_sub K O _ _ hu2)
  have s4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 5) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (c 10) (O.mul_nonneg _ _ (c 6) hw))
    (O.mul_nonneg _ _ (c 2) ww))) (VHPart.le_sub K O _ _ hV)
  have s5 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (c 6) (O.mul_nonneg _ _ (c 5) hw))
    (O.mul_nonneg _ _ (c 3) ww)) (O.mul_nonneg _ _ hw ww)) (VHPart.le_sub K O _ _ hη)
  have r1 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 8) u) (c 29)) (O.mul_nonneg _ _ (c 3) y)
  have r2 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 15) wy) (O.mul_nonneg _ _ (c 3) (O.mul_nonneg _ _ wy w1)))
    (O.mul_nonneg _ _ wy (HeatGoodL.add_nn K O _ _ w1 ww))
  have s6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA hw) (HeatGoodL.add_nn K O _ _ r1 r2)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (HeatGoodL.add_nn K O _ _ s1 s2) s3) s4) s5) s6) (R2aAbs.leq K O _ _ ?_)
  unfold cN
  ring_z

include h1 h10 in
/-- **the start value at 0**: 4 TT(0) ≥ 2 Q³ w A -/
theorem tt0_ge (Q w A V η : R) (G c : Nat → R) (hQ : O.le K.zero Q) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one)
    (hw : O.le K.zero w) (hw1 : O.le w K.one) (hA : O.le K.zero A)
    (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A)) (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hl0 : O.le (K.add (K.add V (K.neg (K.mul (cN K 0) A))) (K.neg η)) (G 0))
    (hu1 : O.le (G 1) (K.add (K.add V (K.neg (K.mul (cN K 1) A))) η))
    (hc0 : c 0 = G 0) (hc1 : c 1 = K.mul (K.mul (cN K 2) Q) (G 1)) :
    O.le (K.mul (K.mul (cN K 2) (pwR K Q 3)) (K.mul w A)) (K.mul (cN K 4) (TT K Q c 0)) := by
  have s := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (ThetaDup5.pw_nn K O Q hQ h1 3))
    (start0 K O h1 w A V η (G 0) (G 1) hw hw1 hA hV hη hl0 hu1)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 10) _ (B2Box.pos_succ K O h1 h10 9)
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  show _ = K.mul (cN K 10) (K.add (K.mul (cN K 4) (K.add (K.mul (K.mul (cN K 2) (pwR K Q 3)) (c 0)) (K.neg (K.mul (cN K 1) (c 1)))))
    (K.neg (K.mul (K.mul (cN K 2) (pwR K Q 3)) (K.mul w A))))
  have p3 : pwR K Q 3 = K.mul (pwR K Q 2) Q := rfl
  have e : ∀ x : R, K.mul (K.mul (pwR K Q 2) Q) (K.mul (K.add K.one w) x) = K.mul Q x := fun x => by
    rw [show K.mul (K.mul (pwR K Q 2) Q) (K.mul (K.add K.one w) x) = K.mul (K.mul (K.add K.one w) (pwR K Q 2)) (K.mul Q x) by lib_ring, hz]
    lib_ring
  have e' := e (G 1)
  rw [hc0, hc1, p3]
  generalize G 0 = g0
  generalize G 1 = g1 at e' ⊢
  generalize pwR K Q 2 = z at e' ⊢
  rw [show K.mul (K.mul (cN K 2) (K.mul z Q)) (K.add (K.mul (cN K 40) (K.add g0 (K.neg (K.mul (K.add K.one w) g1)))) (K.neg (K.mul (cN K 10) (K.mul w A))))
      = K.add (K.mul (K.mul (cN K 2) (K.mul z Q)) (K.add (K.mul (cN K 40) g0) (K.neg (K.mul (cN K 10) (K.mul w A)))))
          (K.neg (K.mul (K.mul (cN K 2) (cN K 40)) (K.mul (K.mul z Q) (K.mul (K.add K.one w) g1)))) by lib_ring, e']
  unfold cN
  ring_z

include h1 h10 in
/-- **the start value at 1**: TT(1) ≥ Q⁶ w A -/
theorem tt1_ge (Q w A V η : R) (G c : Nat → R) (hQ : O.le K.zero Q) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one)
    (hw : O.le K.zero w) (hw1 : O.le w K.one) (hw9 : O.le (K.mul (cN K 9) w) K.one) (hA : O.le K.zero A)
    (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A)) (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hu0 : O.le (G 0) (K.add (K.add V (K.neg (K.mul (cN K 0) A))) η))
    (hl1 : O.le (K.add (K.add V (K.neg (K.mul (cN K 1) A))) (K.neg η)) (G 1))
    (hu2 : O.le (G 2) (K.add (K.add V (K.neg (K.mul (cN K 4) A))) η))
    (hc0 : c 0 = G 0) (hc1 : c 1 = K.mul (K.mul (cN K 2) Q) (G 1)) (hr : Rec K Q G c 0) :
    O.le (K.mul (K.mul (pwR K Q 2) (K.mul (pwR K Q 2) (pwR K Q 2))) (K.mul w A)) (TT K Q c 1) := by
  have hc2 : c 2 = K.add (c 0) (K.mul (K.mul (cN K 2) (pwR K Q 4)) (G 2)) := hr
  have z0 := ThetaDup5.pw_nn K O Q hQ h1 2
  have s := O.mul_nonneg _ _ (O.mul_nonneg _ _ z0 (O.mul_nonneg _ _ z0 z0))
    (start1 K O h1 w A V η (G 0) (G 1) (G 2) hw hw1 hw9 hA hV hη hu0 hl1 hu2)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 10) _ (B2Box.pos_succ K O h1 h10 9)
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  show _ = K.mul (cN K 10) (K.add (K.add (K.mul (K.mul (cN K 3) (pwR K Q 5)) (c 1)) (K.neg (K.mul (cN K 2) (c 2))))
    (K.neg (K.mul (K.mul (pwR K Q 2) (K.mul (pwR K Q 2) (pwR K Q 2))) (K.mul w A))))
  have p5 : pwR K Q 5 = K.mul (K.mul (K.mul (pwR K Q 2) Q) Q) Q := rfl
  have p4 : pwR K Q 4 = K.mul (K.mul (pwR K Q 2) Q) Q := rfl
  have qq : K.mul Q Q = pwR K Q 2 := by
    show K.mul Q Q = K.mul (K.mul K.one Q) Q
    lib_ring
  have f5 : K.mul (pwR K Q 5) Q = K.mul (pwR K Q 2) (K.mul (pwR K Q 2) (pwR K Q 2)) := by
    rw [p5, ← qq]
    lib_ring
  have f4 : pwR K Q 4 = K.mul (pwR K Q 2) (pwR K Q 2) := by
    rw [p4, ← qq]
    lib_ring
  rw [hc2, hc1, hc0, f4, show ∀ g : R, K.mul (K.mul (cN K 3) (pwR K Q 5)) (K.mul (K.mul (cN K 2) Q) g)
      = K.mul (K.mul (cN K 3) (cN K 2)) (K.mul (K.mul (pwR K Q 5) Q) g) from fun g => by lib_ring, f5]
  generalize G 0 = g0
  generalize G 1 = g1
  generalize G 2 = g2
  generalize pwR K Q 2 = z at hz ⊢
  have a1 : K.mul (K.mul z (K.mul z z)) (K.mul (K.mul (K.add K.one w) (K.mul (K.add K.one w) (K.add K.one w))) g0) = g0 := by
    rw [show K.mul (K.mul z (K.mul z z)) (K.mul (K.mul (K.add K.one w) (K.mul (K.add K.one w) (K.add K.one w))) g0)
      = K.mul (K.mul (K.mul (K.add K.one w) z) (K.mul (K.mul (K.add K.one w) z) (K.mul (K.add K.one w) z))) g0 by lib_ring, hz]
    lib_ring
  have a2 : K.mul (K.mul z (K.mul z z)) (K.mul (K.add K.one w) g2) = K.mul (K.mul z z) g2 := by
    rw [show K.mul (K.mul z (K.mul z z)) (K.mul (K.add K.one w) g2) = K.mul (K.mul (K.add K.one w) z) (K.mul (K.mul z z) g2) by lib_ring, hz]
    lib_ring
  generalize K.add K.one w = W at a1 a2 ⊢
  rw [show K.mul (K.mul z (K.mul z z)) (K.add (K.mul (cN K 10) (K.add (K.add (K.mul (cN K 6) g1)
        (K.neg (K.mul (K.mul (cN K 2) (K.mul W (K.mul W W))) g0))) (K.neg (K.mul (K.mul (cN K 4) W) g2)))) (K.neg (K.mul (cN K 10) (K.mul w A))))
      = K.add (K.add (K.add (K.mul (K.mul z (K.mul z z)) (K.mul (cN K 10) (K.mul (cN K 6) g1)))
          (K.neg (K.mul (K.mul (cN K 10) (cN K 2)) (K.mul (K.mul z (K.mul z z)) (K.mul (K.mul W (K.mul W W)) g0)))))
          (K.neg (K.mul (K.mul (cN K 10) (cN K 4)) (K.mul (K.mul z (K.mul z z)) (K.mul W g2)))))
          (K.neg (K.mul (K.mul z (K.mul z z)) (K.mul (cN K 10) (K.mul w A)))) by lib_ring, a1, a2]
  unfold cN
  ring_z

/-- **a row with the factor 1 + μ is strict** -/
theorem end_ge (Q μ : R) (c : Nat → R) (n : Nat)
    (h : O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (c (n + 1))) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (c n)))) :
    O.le (K.mul μ (K.mul (K.mul (cN K (n + 2)) (pwR K Q (2 * n + 3))) (c n))) (K.mul (K.add K.one μ) (TT K Q c n)) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ h) (R2aAbs.leq K O _ _ ?_)
  unfold TT
  lib_ring

end HeatMargin

#print axioms HeatMargin.hs_step
#print axioms HeatMargin.tt_margin
#print axioms HeatMargin.back_step
#print axioms HeatMargin.start0
#print axioms HeatMargin.start1
#print axioms HeatMargin.tt0_ge
#print axioms HeatMargin.tt1_ge
#print axioms HeatMargin.end_ge
