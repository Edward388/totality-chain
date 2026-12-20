/-
  ym/VGgWide — T45, G78m 6f-A′-2c: the concavity for the box moments gg on the wider range of VLrConc6 (n·w ≤ 3 instead of 4n·w ≤ 5).
  The error budget of VGgCore with (n + j)²w² ≤ 16 and 60000τ ≤ w⁴, carried through VGgForm and VGgNear:
    pt16, pd16, core16   |80m²t| ≤ w²A, |80(dV − m²dA)| ≤ w²A, **|20((dV − m²dA) ± (T − m²t))| ≤ w²A**
    form_both16, near_all16   the box moments Near the theta moments (hG of VLrConc6.conc6)
    mm_le16   (n + j)²w² ≤ 16 for j ≤ 9, from n·w ≤ 3 and 9w ≤ 1
    gg_conc6  **0 ≤ DD(Q; gg(L); w; n)** for n = m + 1 with n·w ≤ 3 and 5n·y ≤ 29 + 5y, y = 2w + w²
  Lean 4 core only, no axioms.
-/
import ym.VGgConc
import ym.VLrConc6

namespace VGgWide

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VBoxRec VGgCore VGgForm

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x w A0 T t dA dV mm τ : R)
  (hx0 : O.le K.zero x) (hxw : O.le x w) (hx10 : O.le (K.mul (cN K 10) x) K.one) (hw1 : O.le w K.one)
  (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O A0) (hA1 : O.le K.one A0)
  (h3 : O.le (cN K 3) (K.mul (K.mul A0 A0) x))

include h1 h10 hx0 hxw hx10 hwp hA h3 in
theorem pt16 (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 16))
    (ht : B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul A0 t))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 80) (K.mul mm t)) := by
  have w0 := O.le_trans _ _ _ hx0 hxw
  have h := b_smul K O (K.mul (cN K 80) mm) _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) hm0) ht
  have W := wa K O h1 x w A0 hx0 hxw hx10 hwp hA h3
  have xx := O.mul_nonneg _ _ hx0 hx0
  have d1 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hxw) (HeatGoodL.add_nn K O _ _ w0 hx0)
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) hm0) xx) d1
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) xx) (VHPart.le_sub K O _ _ hm)
  have q3 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 43) (VHPart.le_sub K O _ _ W)
  have q6 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) xx
  have q4 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 686) (O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0) (O.mul_nonneg _ _ hA.1 hA.1))
  have h' := b_mono K O _ (K.mul (K.mul (cN K 729) A0) (K.mul (K.mul w w) A0)) _ h
    (lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3) q6) q4) (by unfold cN; ring_z))
  have c := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 728) hA
  exact b_cancel K O _ _ _ c (b_eq K O _ _ _ _ h' rfl (by unfold cN; ring_z))

include h1 h10 hx0 hxw hwp hA hA1 hw1 in
theorem pd16 (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 16))
    (hdA0 : O.le K.zero dA) (hdA : O.le dA (K.mul (cN K 32) τ)) (hdV0 : O.le K.zero dV) (hdV : O.le dV (K.mul (cN K 32) τ))
    (hτ : O.le (K.mul (cN K 60000) τ) (K.mul (K.mul w w) (K.mul w w))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 80) (K.add dV (K.neg (K.mul mm dA)))) := by
  have w0 := O.le_trans _ _ _ hx0 hxw
  have τ0 : O.le K.zero (K.mul (cN K 32) τ) := O.le_trans _ _ _ hdA0 hdA
  have hb : B K O (K.mul (K.mul (cN K 32) τ) (K.add K.one mm)) (K.add dV (K.neg (K.mul mm dA))) := by
    constructor
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ hdV0 (O.mul_nonneg _ _ hm0 (VHPart.le_sub K O _ _ hdA))) τ0)
        (by unfold cN; ring_z)
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hdV) (O.mul_nonneg _ _ hm0 hdA0))
        (O.mul_nonneg _ _ hm0 τ0)) (by unfold cN; ring_z)
  have h := b_smul K O (cN K 80) _ _ (B2Box.cN_nn K O h1 80) hb
  have t0 : O.le K.zero τ := by
    have p := B2Box.pos_succ K O h1 h10 31
    exact B2Box.nn_cancel K O _ _ p τ0
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2560) t0)
    (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hw1) (O.mul_nonneg _ _ w0 (VHPart.le_sub K O _ _ hw1)))
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2560) t0) (VHPart.le_sub K O _ _ hm)
  have q3 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16480) t0
  have q4 := VHPart.le_sub K O _ _ hτ
  have q5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0) (O.mul_nonneg _ _ w0 w0)) (VHPart.le_sub K O _ _ hA1)
  have ww : YMChain.Pos K O (K.mul w w) := B2Box.pos_mul K O _ _ hwp hwp
  have le : O.le (K.mul (cN K 80) (K.mul (K.mul (cN K 32) τ) (K.add K.one mm))) (K.mul (K.mul w w) A0) := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ ww
    exact O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3) q4) q5)
      (R2aAbs.leq K O _ _ (by unfold cN; ring_z))
  exact b_mono K O _ _ _ h le

include h1 h10 hx0 hxw hx10 hwp hA hA1 hw1 h3 in
theorem core16 (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 16))
    (hT : B K O (K.mul (cN K 3) (K.mul x x)) (K.mul (cN K 4) (K.mul A0 T)))
    (ht : B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul A0 t)))
    (hdA0 : O.le K.zero dA) (hdA : O.le dA (K.mul (cN K 32) τ)) (hdV0 : O.le K.zero dV) (hdV : O.le dV (K.mul (cN K 32) τ))
    (hτ : O.le (K.mul (cN K 60000) τ) (K.mul (K.mul w w) (K.mul w w))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 20) (K.add (K.add dV (K.neg (K.mul mm dA))) (K.add T (K.neg (K.mul mm t)))))
    ∧ B K O (K.mul (K.mul w w) A0) (K.mul (cN K 20) (K.add (K.add dV (K.neg (K.mul mm dA))) (K.neg (K.add T (K.neg (K.mul mm t)))))) := by
  have a := pd16 K O h1 h10 x w A0 dA dV mm τ hx0 hxw hw1 hwp hA hA1 hm0 hm hdA0 hdA hdV0 hdV hτ
  have b := pT K O h1 h10 x w A0 T hx0 hxw hx10 hwp hA h3 hT
  have c := pt16 K O h1 h10 x w A0 t mm hx0 hxw hx10 hwp hA h3 hm0 hm ht
  have e := b_add K O _ _ _ _ b (b_neg K O _ _ c)
  have p4 := B2Box.pos_succ K O h1 h10 3
  constructor
  · have s := b_add K O _ _ _ _ a e
    exact b_cancel K O (cN K 4) _ _ p4 (b_eq K O _ _ _ _ s (by unfold cN; ring_z) (by unfold cN; ring_z))
  · have s := b_add K O _ _ _ _ a (b_neg K O _ _ e)
    exact b_cancel K O (cN K 4) _ _ p4 (b_eq K O _ _ _ _ s (by unfold cN; ring_z) (by unfold cN; ring_z))
end

section
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q w : R) (N d m : Nat)
  (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
  (hx0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q)))) (hxw : O.le (K.add K.one (K.neg (K.mul Q Q))) w)
  (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (hw1 : O.le w K.one)
  (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O (th3 K Q N)) (hA1 : O.le K.one (th3 K Q N))
  (h3 : O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q)))))
  (hd : d ≤ 16)
  (hT : B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q (N + d)) (AltDiff.tS K (VThEv.g2 K Q) (N + d)))))
  (ht : B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q (N + d)) (th4 K Q (N + d)))))
  (hm : O.le (K.mul (cN K (m * m)) (K.mul w w)) (cN K 16))
  (hτ : O.le (K.mul (cN K 60000) (VGgTail.tau K Q N)) (K.mul (K.mul w w) (K.mul w w)))

include h1 h10 hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 h3 hd hT ht hm hτ in
theorem form_both16 : B K O (K.mul (K.mul w w) (th3 K Q N))
      (K.mul (cN K 20) (K.add (Ev K Q (N + d) m) (K.neg (K.add (AltDiff.tU K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (m * m)) (th3 K Q N)))))))
    ∧ B K O (K.mul (K.mul w w) (th3 K Q N))
      (K.mul (cN K 20) (K.add (Od K Q (N + d) m) (K.neg (K.add (AltDiff.tU K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (m * m)) (th3 K Q N))))))) := by
  have wA := VGgTail.win_A K O h1 Q hQ hQ1 N d hd
  have wV := VGgTail.win_V K O h1 Q hQ hQ1 N d hd
  have AW : O.le (th3 K Q N) (th3 K Q (N + d)) := VThetaLo.le_of_sub_nn K O _ _ wA.1
  have hT' := b_shrink K O h1 (cN K 4) _ (th3 K Q N) _ _ (B2Box.cN_nn K O h1 4) hT hA.1 AW
  have ht' := b_shrink K O h1 (cN K 729) _ (th3 K Q N) _ _ (B2Box.cN_nn K O h1 729) ht hA.1 AW
  have c := core16 K O h1 h10 _ w (th3 K Q N) (AltDiff.tS K (VThEv.g2 K Q) (N + d)) (th4 K Q (N + d))
    (K.add (th3 K Q (N + d)) (K.neg (th3 K Q N))) (K.add (AltDiff.tU K (VThEv.g2 K Q) (N + d)) (K.neg (AltDiff.tU K (VThEv.g2 K Q) N)))
    (cN K (m * m)) (VGgTail.tau K Q N) hx0 hxw hx10 hw1 hwp hA hA1 h3 (B2Box.cN_nn K O h1 _) hm hT' ht' wA.1 wA.2 wV.1 wV.2 hτ
  constructor
  · refine b_eq K O _ _ _ _ c.1 rfl ?_
    unfold Ev
    generalize AltDiff.tU K (VThEv.g2 K Q) (N + d) = a
    generalize AltDiff.tU K (VThEv.g2 K Q) N = b
    generalize AltDiff.tS K (VThEv.g2 K Q) (N + d) = c
    generalize th3 K Q (N + d) = e
    generalize th3 K Q N = f
    generalize th4 K Q (N + d) = g
    generalize cN K (m * m) = u
    generalize cN K 20 = v
    lib_ring
  · refine b_eq K O _ _ _ _ c.2 rfl ?_
    unfold Od
    generalize AltDiff.tU K (VThEv.g2 K Q) (N + d) = a
    generalize AltDiff.tU K (VThEv.g2 K Q) N = b
    generalize AltDiff.tS K (VThEv.g2 K Q) (N + d) = c
    generalize th3 K Q (N + d) = e
    generalize th3 K Q N = f
    generalize th4 K Q (N + d) = g
    generalize cN K (m * m) = u
    generalize cN K 20 = v
    lib_ring
end

theorem mm_le16 (h1 : O.le K.zero K.one) (w : R) (n : Nat) (hw0 : O.le K.zero w)
    (hnw : O.le (K.mul (cN K n) w) (cN K 3)) (hw9 : O.le (K.mul (cN K 9) w) K.one) :
    ∀ j, j ≤ 9 → O.le (K.mul (cN K ((n + j) * (n + j))) (K.mul w w)) (cN K 16) := by
  intro j hj
  have cj := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hj) hw0
  have u0 : O.le K.zero (K.mul (cN K (n + j)) w) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) hw0
  have u4 : O.le (K.mul (cN K (n + j)) w) (cN K 4) := by
    have s := O.add_le_add _ _ _ _ hnw (O.le_trans _ _ _ cj hw9)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
    · rw [cN_add K n j]
      generalize cN K n = a
      generalize cN K j = b
      lib_ring
    · unfold cN; ring_z
  have sq := VTh4x.le_mul2 K O _ _ _ _ u0 (B2Box.cN_nn K O h1 4) u4 u4 u0
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ sq (R2aAbs.leq K O _ _ ?_))
  · rw [SU2CharExp.cN_mul K (n + j) (n + j)]
    generalize cN K (n + j) = a
    lib_ring
  · unfold cN; ring_z

theorem near_all16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q w η : R) (p r n : Nat) (hn : n = 2 * p ∨ n = 2 * p + 1)
    (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hx0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q)))) (hxw : O.le (K.add K.one (K.neg (K.mul Q Q))) w)
    (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (hw1 : O.le w K.one)
    (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O (th3 K Q (2 * r + 1))) (hA1 : O.le K.one (th3 K Q (2 * r + 1)))
    (h3 : O.le (cN K 3) (K.mul (K.mul (th3 K Q (2 * r + 1)) (th3 K Q (2 * r + 1))) (K.add K.one (K.neg (K.mul Q Q)))))
    (hT : ∀ d, d ≤ 8 → B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q (2 * r + 1 + d)) (AltDiff.tS K (VThEv.g2 K Q) (2 * r + 1 + d)))))
    (ht : ∀ d, d ≤ 8 → B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q (2 * r + 1 + d)) (th4 K Q (2 * r + 1 + d)))))
    (hm : ∀ j, j ≤ 9 → O.le (K.mul (cN K ((n + j) * (n + j))) (K.mul w w)) (cN K 16))
    (hτ : O.le (K.mul (cN K 60000) (VGgTail.tau K Q (2 * r + 1))) (K.mul (K.mul w w) (K.mul w w)))
    (hη : K.mul (cN K 20) η = K.mul (K.mul w w) (th3 K Q (2 * r + 1))) :
    ∀ j, 2 ≤ j → j ≤ 9 → VSosP.Near K O (VLrConc.rh K w n) (fun j => gg K Q (p + 5 + r) (n + j))
      (AltDiff.tU K (VThEv.g2 K Q) (2 * r + 1)) (th3 K Q (2 * r + 1)) η j := by
  intro j h2 h9
  obtain ⟨d, hd, hor⟩ := VGgNear.pp_all K Q p r n hn j h2 h9
  have hd16 : d ≤ 16 := Nat.le_trans hd (by decide)
  have fb := form_both16 K O h1 h10 Q w (2 * r + 1) d (n + j) hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 h3 hd16 (hT d hd) (ht d hd) (hm j h9) hτ
  rw [← hη] at fb
  cases hor with
  | inl e => exact VGgForm.near_of K O h1 h10 _ _ _ _ _ n j rfl fb.1 _ e
  | inr e => exact VGgForm.near_of K O h1 h10 _ _ _ _ _ n j rfl fb.2 _ e

theorem gg_conc6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q r s w : R)
    (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s) (hs : YMChain.Pos K O s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (hw : K.add K.one w = K.mul r r) (hw9 : O.le (K.mul (cN K 9) w) K.one) (hQ : O.le K.zero Q)
    (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one)
    (m p r' : Nat) (hn : m + 1 = 2 * p ∨ m + 1 = 2 * p + 1)
    (hnw : O.le (K.mul (cN K (m + 1)) w) (cN K 3))
    (h3c : O.le (K.mul (K.mul (cN K 5) (cN K (m + 1))) (K.add (K.mul (cN K 2) w) (K.mul w w)))
      (K.add (cN K 29) (K.mul (cN K 5) (K.add (K.mul (cN K 2) w) (K.mul w w)))))
    (M : Nat) (hM : M ≤ 2 * (r' + 1) + 1)
    (hev : ∀ N, M ≤ N →
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (VThEv.g2 K Q) N))))
    (hτ : O.le (K.mul (cN K 60000) (VGgTail.tau K Q (2 * (r' + 1) + 1))) (K.mul (K.mul w w) (K.mul w w)))
    (hg : O.le (K.mul (cN K 10) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)))) (K.mul (K.mul s s) s)) :
    O.le K.zero (VLrConc.DD K Q (gg K Q (p + 5 + (r' + 1))) w (m + 1)) := by
  -- Q ≤ 1 and x = 1 − Q² ≥ 0
  have hQ1 : O.le Q K.one := by
    refine lby K O Q K.one (K.mul Q s) (O.mul_nonneg _ _ hQ hs.1) ?_
    rw [← hr, hrs]; lib_ring
  have hx0 : O.le K.zero (K.add K.one (K.neg (K.mul Q Q))) :=
    lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hQ1) (O.mul_nonneg _ _ hQ (VHPart.le_sub K O _ _ hQ1))) (by lib_ring)
  have e1 : K.mul (K.add K.one w) (K.mul Q Q) = K.one := by
    rw [hw, show K.mul (K.mul r r) (K.mul Q Q) = K.mul (K.mul Q r) (K.mul Q r) by lib_ring, hr]; lib_ring
  have e : K.mul w (K.mul Q Q) = K.add K.one (K.neg (K.mul Q Q)) := by
    rw [show K.mul w (K.mul Q Q) = K.add (K.mul (K.add K.one w) (K.mul Q Q)) (K.neg (K.mul Q Q)) by lib_ring, e1]
  have ew : w = K.mul s (K.add s (cN K 2)) := by
    rw [show w = K.add (K.add K.one w) (K.neg K.one) by lib_ring, hw, hrs]
    unfold cN; ring_z
  have hwp : YMChain.Pos K O w := by
    rw [ew]
    exact B2Box.pos_mul K O _ _ hs ⟨HeatGoodL.add_nn K O _ _ hs.1 (B2Box.cN_nn K O h1 2),
      DiagRho.add_ne K O _ _ hs.1 (B2Box.cN_nn K O h1 2) (B2Box.pos_succ K O h1 h10 1).2⟩
  have hxw : O.le (K.add K.one (K.neg (K.mul Q Q))) w := by
    refine lby K O _ _ (K.mul w (K.add K.one (K.neg (K.mul Q Q)))) (O.mul_nonneg _ _ hwp.1 hx0) ?_
    calc K.mul w (K.add K.one (K.neg (K.mul Q Q))) = K.add w (K.neg (K.mul w (K.mul Q Q))) := by lib_ring
      _ = K.add w (K.neg (K.add K.one (K.neg (K.mul Q Q)))) := by rw [e]
  have hw1 : O.le w K.one := by
    refine lby K O _ _ (K.add (K.add K.one (K.neg (K.mul (cN K 9) w))) (K.mul (cN K 8) w))
      (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hw9) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) hwp.1)) ?_
    unfold cN; ring_z
  have hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one := by
    show K.mul (K.add K.one w) (K.mul (K.mul K.one Q) Q) = K.one
    rw [show K.mul (K.mul K.one Q) Q = K.mul Q Q by lib_ring]; exact e1
  -- the reference window
  have hA1 : O.le K.one (th3 K Q (2 * (r' + 1) + 1)) := VVarWin.an_one K O h1 Q hQ _
  have hA : YMChain.Pos K O (th3 K Q (2 * (r' + 1) + 1)) :=
    ⟨O.le_trans _ _ _ h1 hA1, fun z => h10 (O.le_antisymm _ _ (by rw [z] at hA1; exact hA1) h1)⟩
  have ev0 := hev _ hM
  have hT : ∀ d, d ≤ 8 → _ := fun d _ => (hev (2 * (r' + 1) + 1 + d) (Nat.le_trans hM (Nat.le_add_right _ d))).2.2
  have ht : ∀ d, d ≤ 8 → _ := fun d _ => (hev (2 * (r' + 1) + 1 + d) (Nat.le_trans hM (Nat.le_add_right _ d))).2.1
  have hm := mm_le16 K O h1 w (m + 1) hwp.1 hnw hw9
  have n20 : cN K 20 ≠ K.zero := (B2Box.pos_succ K O h1 h10 19).2
  have hη : K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
      = K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1)) := by
    rw [show K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
        = K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (K.mul (cN K 20) (F.inv (cN K 20))) by lib_ring, F.mul_inv _ n20]
    lib_ring
  have near := near_all16 K O h1 h10 Q w _ p (r' + 1) (m + 1) hn hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 ev0.1 hT ht hm hτ hη
  -- the variance window
  have v := VVarWin.win K O Q r s hr hrs h1 h10 hs hs9 hQ hQ1 w hw (2 * r' + 1) hg
  rw [show 2 * r' + 1 + 2 = 2 * (r' + 1) + 1 by lib_nat] at v
  have eV : VMomBd.VN K Q (2 * (r' + 1) + 1) = AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1) :=
    VGgSplit.tU_ext K _ _ (fun c => K.mul_comm _ _) _
  rw [eV] at v
  exact VLrConc6.conc6 K O h1 h10 Q w hz hwp hw9 m h3c (gg K Q (p + 5 + (r' + 1))) _ _ _ hA.1 v.1 v.2 (R2aAbs.leq K O _ _ hη) near

#print axioms VGgWide.pt16
#print axioms VGgWide.pd16
#print axioms VGgWide.core16
#print axioms VGgWide.form_both16
#print axioms VGgWide.mm_le16
#print axioms VGgWide.near_all16
#print axioms VGgWide.gg_conc6

end VGgWide
