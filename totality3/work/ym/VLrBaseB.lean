/-
  ym/VLrBaseB — T45, G78m 6f-A′-2c: the base conditions of the heat-lr recursion for the box coefficients (VBoxRec), box length L = r' + 5.
  With Q·r = 1, r = 1 + s, 1 + w = r², 9s ≤ 1, 9w ≤ 1, 10(1 − Q²) ≤ 1 (Cx) and the theta bounds at the windows from 2r' + 3 on (Wd):
    ctx, wnd    the derived bounds on Q, x = 1 − Q², w and on A_N, V_N at N = 2r' + 3
    pp04, flat  the moments gg(0), …, gg(4) are within η of V_N − j²A_N, 20η = w²A_N
    base        **TT(1) ≥ 0, II(0) ≥ 0, II(1) ≥ 0** (certificates VLrBaseC through VLrBase)
    tt_zero     **TT(0) ≥ 0** at every box length (HeatN0Box.lr_n0)
  Lean 4 core only, no axioms.
-/
import ym.VLrBase
import ym.VGgWide
import ym.HeatN0Box

namespace VLrBaseB

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VLrRec VBoxRec VGgCore VGgForm

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the parameters: Q·r = 1, r = 1 + s, 1 + w = r² -/
structure Cx (Q r s w : R) : Prop where
  hr : K.mul Q r = K.one
  hrs : r = K.add K.one s
  hs : YMChain.Pos K O s
  hs9 : O.le (K.mul (cN K 9) s) K.one
  hw : K.add K.one w = K.mul r r
  hw9 : O.le (K.mul (cN K 9) w) K.one
  hQ : O.le K.zero Q
  hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one

/-- the theta bounds at the windows N ≥ 2r' + 3 and the two tail conditions -/
structure Wd (Q s w : R) (r' : Nat) : Prop where
  hev : ∀ N, 2 * (r' + 1) + 1 ≤ N →
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (VThEv.g2 K Q) N)))
  hτ : O.le (K.mul (cN K 60000) (VGgTail.tau K Q (2 * (r' + 1) + 1))) (K.mul (K.mul w w) (K.mul w w))
  hg : O.le (K.mul (cN K 10) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)))) (K.mul (K.mul s s) s)

theorem ctx (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q r s w : R) (C : Cx K O Q r s w) :
    O.le Q K.one ∧ O.le K.zero (K.add K.one (K.neg (K.mul Q Q))) ∧ O.le (K.add K.one (K.neg (K.mul Q Q))) w
    ∧ O.le w K.one ∧ YMChain.Pos K O w ∧ K.mul (K.add K.one w) (pwR K Q 2) = K.one ∧ w = K.mul s (K.add s (cN K 2)) := by
  have hr := C.hr
  have hrs := C.hrs
  have hs := C.hs
  have hw := C.hw
  have hQ := C.hQ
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
      (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ C.hw9) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) hwp.1)) ?_
    unfold cN; ring_z
  have hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one := by
    show K.mul (K.add K.one w) (K.mul (K.mul K.one Q) Q) = K.one
    rw [show K.mul (K.mul K.one Q) Q = K.mul Q Q by lib_ring]; exact e1
  exact ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩

/-- the reference window N = 2r' + 3: 20η = w²A, 1 ≤ A, 2wV ≤ (2 + w)A -/
theorem wnd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q r s w : R) (C : Cx K O Q r s w) (r' : Nat)
    (W : Wd K O Q s w r') :
    ∃ η, K.mul (cN K 20) η = K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1)) ∧ YMChain.Pos K O (th3 K Q (2 * (r' + 1) + 1))
      ∧ O.le K.one (th3 K Q (2 * (r' + 1) + 1))
      ∧ O.le (K.mul (cN K 2) (K.mul w (AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1))))
          (K.mul (K.add (cN K 2) w) (th3 K Q (2 * (r' + 1) + 1))) := by
  have hQ1 := (ctx K O h1 h10 Q r s w C).1
  have hA1 : O.le K.one (th3 K Q (2 * (r' + 1) + 1)) := VVarWin.an_one K O h1 Q C.hQ _
  have hA : YMChain.Pos K O (th3 K Q (2 * (r' + 1) + 1)) :=
    ⟨O.le_trans _ _ _ h1 hA1, fun z => h10 (O.le_antisymm _ _ (by rw [z] at hA1; exact hA1) h1)⟩
  have n20 : cN K 20 ≠ K.zero := (B2Box.pos_succ K O h1 h10 19).2
  have hη : K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
      = K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1)) := by
    rw [show K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
        = K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (K.mul (cN K 20) (F.inv (cN K 20))) by lib_ring, F.mul_inv _ n20]
    lib_ring
  have v := VVarWin.win K O Q r s C.hr C.hrs h1 h10 C.hs C.hs9 C.hQ hQ1 w C.hw (2 * r' + 1) W.hg
  rw [show 2 * r' + 1 + 2 = 2 * (r' + 1) + 1 by lib_nat] at v
  have eV : VMomBd.VN K Q (2 * (r' + 1) + 1) = AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1) :=
    VGgSplit.tU_ext K _ _ (fun c => K.mul_comm _ _) _
  rw [eV] at v
  exact ⟨_, hη, hA, hA1, v.2⟩

theorem ev04 (P : Nat → Prop) (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) : ∀ j, j ≤ 4 → P j
  | 0, _ => a0
  | 1, _ => a1
  | 2, _ => a2
  | 3, _ => a3
  | 4, _ => a4
  | j + 5, h => absurd h (by
      intro h'
      exact Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h')))))

/-- gg(j), j ≤ 4, in the box ρ + 4 is a parity form at the window 2ρ + 1 + d, d ≤ 8 -/
theorem pp04 (Q : R) (ρ : Nat) : ∀ j, j ≤ 4 →
    ∃ d, d ≤ 8 ∧ (gg K Q (ρ + 4) j = Ev K Q (2 * ρ + 1 + d) j ∨ gg K Q (ρ + 4) j = Od K Q (2 * ρ + 1 + d) j) := by
  apply ev04
  · have e := VGgSplit.gg_even2 K Q 0 (4 + ρ)
    rw [show 0 + (4 + ρ) = ρ + 4 by lib_nat, show 2 * (4 + ρ) + 1 = 2 * ρ + 1 + 8 by lib_nat] at e
    exact ⟨8, by decide, Or.inl e⟩
  · have e := VGgSplit.gg_odd2 K Q 0 (3 + ρ)
    rw [show 0 + 1 + (3 + ρ) = ρ + 4 by lib_nat, show 2 * (3 + ρ) + 1 = 2 * ρ + 1 + 6 by lib_nat] at e
    exact ⟨6, by decide, Or.inr e⟩
  · have e := VGgSplit.gg_even2 K Q 1 (3 + ρ)
    rw [show 1 + (3 + ρ) = ρ + 4 by lib_nat, show 2 * (3 + ρ) + 1 = 2 * ρ + 1 + 6 by lib_nat] at e
    exact ⟨6, by decide, Or.inl e⟩
  · have e := VGgSplit.gg_odd2 K Q 1 (2 + ρ)
    rw [show 1 + 1 + (2 + ρ) = ρ + 4 by lib_nat, show 2 * (2 + ρ) + 1 = 2 * ρ + 1 + 4 by lib_nat] at e
    exact ⟨4, by decide, Or.inr e⟩
  · have e := VGgSplit.gg_even2 K Q 2 (2 + ρ)
    rw [show 2 + (2 + ρ) = ρ + 4 by lib_nat, show 2 * (2 + ρ) + 1 = 2 * ρ + 1 + 4 by lib_nat] at e
    exact ⟨4, by decide, Or.inl e⟩

/-- the two-sided bound with η -/
theorem bnd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (g V M η : R)
    (h : B K O (K.mul (cN K 20) η) (K.mul (cN K 20) (K.add g (K.neg (K.add V (K.neg M)))))) :
    O.le (K.add (K.add V (K.neg M)) (K.neg η)) g ∧ O.le g (K.add (K.add V (K.neg M)) η) := by
  have b := b_cancel K O (cN K 20) _ _ (B2Box.pos_succ K O h1 h10 19) h
  constructor
  · exact lby K O _ _ _ (VHPart.le_sub K O _ _ b.1) (by lib_ring)
  · exact lby K O _ _ _ (VHPart.le_sub K O _ _ b.2) (by lib_ring)

/-- **gg(j) within η of V − j²A for j ≤ 4** -/
theorem flat (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q r s w η : R) (C : Cx K O Q r s w) (r' : Nat) (W : Wd K O Q s w r')
    (hη : K.mul (cN K 20) η = K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1)))
    (hA : YMChain.Pos K O (th3 K Q (2 * (r' + 1) + 1))) (hA1 : O.le K.one (th3 K Q (2 * (r' + 1) + 1))) :
    ∀ j, j ≤ 4 →
      O.le (K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1)) (K.neg (K.mul (cN K (j * j)) (th3 K Q (2 * (r' + 1) + 1))))) (K.neg η))
        (gg K Q (r' + 1 + 4) j)
      ∧ O.le (gg K Q (r' + 1 + 4) j)
        (K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1)) (K.neg (K.mul (cN K (j * j)) (th3 K Q (2 * (r' + 1) + 1))))) η) := by
  intro j hj
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  obtain ⟨d, hd, hor⟩ := pp04 K Q (r' + 1) j hj
  have ev0 := (W.hev _ (Nat.le_refl _)).1
  have evd := W.hev (2 * (r' + 1) + 1 + d) (Nat.le_add_right _ d)
  have z0 : O.le (K.mul (cN K 0) w) (cN K 3) :=
    O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by show K.mul K.zero w = K.zero; lib_ring)) (B2Box.cN_nn K O h1 3)
  have hm := VGgWide.mm_le16 K O h1 w 0 hwp.1 z0 C.hw9 j (Nat.le_trans hj (by decide))
  rw [Nat.zero_add] at hm
  have fb := VGgWide.form_both16 K O h1 h10 Q w (2 * (r' + 1) + 1) d j C.hQ hQ1 hx0 hxw C.hx10 hw1 hwp hA hA1 ev0
    (Nat.le_trans hd (by decide)) evd.2.2 evd.2.1 hm W.hτ
  rw [← hη] at fb
  cases hor with
  | inl e => rw [e]; exact bnd K O h1 h10 _ _ _ _ fb.1
  | inr e => rw [e]; exact bnd K O h1 h10 _ _ _ _ fb.2

/-- the three base conditions for abstract moments G and coefficients c -/
theorem base_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q w V A η : R) (G c : Nat → R) (hQ : O.le K.zero Q)
    (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one) (hwp : YMChain.Pos K O w) (hw9 : O.le (K.mul (cN K 9) w) K.one)
    (hA : O.le K.zero A) (hV : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A))
    (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (b : ∀ j, j ≤ 4 → O.le (K.add (K.add V (K.neg (K.mul (cN K (j * j)) A))) (K.neg η)) (G j)
      ∧ O.le (G j) (K.add (K.add V (K.neg (K.mul (cN K (j * j)) A))) η))
    (hc0 : c 0 = G 0) (hc1 : c 1 = K.mul (K.mul (cN K 2) Q) (G 1)) (hrec : Rec K Q G c 0) :
    O.le K.zero (TT K Q c 1) ∧ O.le K.zero (II K Q G c 0) ∧ O.le K.zero (II K Q G c 1) := by
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have b3 := b 3 (by decide)
  have b4 := b 4 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact VLrBase.t1_of K O h1 Q w G c hQ hz hc0 hc1 hrec
      (VLrBaseC.t1 K O h1 h10 w A V η (G 0) (G 1) (G 2) (G 3) (G 4) hwp hw9 hA hV hη b0.2 b1.1 b2.2)
  · exact VLrBase.i0_of K O h1 Q w G c hQ hz hc0 hc1 hrec
      (VLrBaseC.i0 K O h1 h10 w A V η (G 0) (G 1) (G 2) (G 3) (G 4) hwp hw9 hA hV hη b1.2 b2.1 b3.2)
  · exact VLrBase.i1_of K O h1 Q w G c hQ hz hc0 hc1 hrec
      (VLrBaseC.i1 K O h1 h10 w A V η (G 0) (G 1) (G 2) (G 3) (G 4) hwp hw9 hA hV hη b0.2 b2.2 b3.1 b4.2)

/-- **the base conditions TT(1), II(0), II(1) ≥ 0 in the box r' + 5** -/
theorem base (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q r s w : R) (C : Cx K O Q r s w) (r' : Nat)
    (W : Wd K O Q s w r') :
    O.le K.zero (TT K Q (cc K Q (r' + 1 + 4)) 1)
    ∧ O.le K.zero (II K Q (gg K Q (r' + 1 + 4)) (cc K Q (r' + 1 + 4)) 0)
    ∧ O.le K.zero (II K Q (gg K Q (r' + 1 + 4)) (cc K Q (r' + 1 + 4)) 1) := by
  obtain ⟨hQ1, hx0, hxw, hw1, hwp, hz, ew⟩ := ctx K O h1 h10 Q r s w C
  obtain ⟨η, hη, hA, hA1, hV⟩ := wnd K O h1 h10 F Q r s w C r' W
  exact base_abs K O h1 h10 Q w _ _ η (gg K Q (r' + 1 + 4)) (cc K Q (r' + 1 + 4)) C.hQ hz hwp C.hw9 hA.1 hV (R2aAbs.leq K O _ _ hη)
    (flat K O h1 h10 Q r s w η C r' W hη hA hA1) (VBoxRec.e0 K Q (r' + 1 + 3)) (VBoxRec.e1 K Q (r' + 1 + 3))
    (VBoxRec.rec K Q (r' + 1 + 4) 0 (Nat.le_trans (by decide) (Nat.le_add_left 4 (r' + 1))))

section n0
open HeatR MigdalCone

/-- heat-lr at an even index in the form TT ≥ 0 -/
theorem tt_of_lr (h1 : O.le K.zero K.one) (Q : R) (p L : Nat)
    (h : O.le (K.mul (cN K (2 * p + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p)) (pwR K (K.mul Q Q) 2)))))) :
    O.le K.zero (TT K Q (cc K Q L) (2 * p)) := by
  rw [HeatAsmG.cgc_evenG K Q p L, HeatAsmG.cgc_oddG K Q p L] at h
  have h' : O.le (K.mul (cN K (2 * p + 1)) (CO K Q L p)) (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (CE K Q L p))) := h
  show O.le K.zero (K.add (K.mul (K.mul (cN K (2 * p + 2)) (pwR K Q (2 * (2 * p) + 3))) (cc K Q L (2 * p)))
    (K.neg (K.mul (cN K (2 * p + 1)) (cc K Q L (2 * p + 1)))))
  rw [cc_even, cc_odd, show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
  refine O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ h')) (R2aAbs.leq K O _ _ ?_)
  unfold VBoxRec.four
  generalize CE K Q L p = e
  generalize CO K Q L p = o
  generalize pwR K Q (4 * p + 3) = z
  generalize cN K (2 * p + 1) = a
  generalize cN K (2 * p + 2) = b
  generalize cN K 4 = f
  lib_ring

/-- **TT(0) ≥ 0 at every box length** -/
theorem tt_zero (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (N : Nat) (hN : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q)))) (L : Nat) : O.le K.zero (TT K Q (cc K Q L) 0) :=
  tt_of_lr K O h1 Q 0 L (HeatN0Box.lr_n0 K O h1 h10 Q hQ0 hQ1 N hN L)

end n0

#print axioms VLrBaseB.ctx
#print axioms VLrBaseB.wnd
#print axioms VLrBaseB.pp04
#print axioms VLrBaseB.flat
#print axioms VLrBaseB.base_abs
#print axioms VLrBaseB.base
#print axioms VLrBaseB.tt_of_lr
#print axioms VLrBaseB.tt_zero

end VLrBaseB
