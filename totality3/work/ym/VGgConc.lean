/-
  ym/VGgConc — T45, G78m 6f-A′-2c: the concavity of VLrConc.conc for the box moments gg.
  Q·r = 1, r = 1 + s, 1 + w = r², 9s ≤ 1, 9w ≤ 1, 10(1 − Q²) ≤ 1; box L = p + 5 + (r' + 1), n = 2p or 2p + 1:
    mm_le     (n + j)²w² ≤ 6 for j ≤ 9, from 4nw ≤ 5 and 9w ≤ 1
    gg_conc   **0 ≤ DD(Q; gg(L); w; n)**  (the second difference of J/((n+1)(n+4)²) for the box), given the theta bounds of
              VThEv from a window M ≤ 2r' + 3 on, 20000τ ≤ w⁴ at the window 2r' + 3 and 10·Q^((2r'+2)²) ≤ s³
  Lean 4 core only, no axioms.
-/
import ym.VGgNear
import ym.VVarWin
import ym.OField

namespace VGgConc

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3 VBoxRec VGgCore

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem mm_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w : R) (n : Nat) (hw0 : O.le K.zero w)
    (h4 : O.le (K.mul (cN K 4) (K.mul (cN K n) w)) (cN K 5)) (hw9 : O.le (K.mul (cN K 9) w) K.one) :
    ∀ j, j ≤ 9 → O.le (K.mul (cN K ((n + j) * (n + j))) (K.mul w w)) (cN K 6) := by
  intro j hj
  have cj := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ hj) hw0
  have u0 : O.le K.zero (K.mul (cN K 4) (K.mul (cN K (n + j)) w)) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) hw0)
  have u9 : O.le (K.mul (cN K 4) (K.mul (cN K (n + j)) w)) (cN K 9) := by
    have s := O.add_le_add _ _ _ _ h4 (O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ cj hw9) (B2Box.cN_nn K O h1 4))
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
    · rw [cN_add K n j]
      generalize cN K n = a
      generalize cN K j = b
      generalize cN K 4 = c
      lib_ring
    · unfold cN; ring_z
  have sq := VTh4x.le_mul2 K O _ _ _ _ u0 (B2Box.cN_nn K O h1 9) u9 u9 u0
  have p16 := B2Box.pos_succ K O h1 h10 15
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ p16
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ sq) (B2Box.cN_nn K O h1 15)) (R2aAbs.leq K O _ _ ?_)
  rw [SU2CharExp.cN_mul K (n + j) (n + j)]
  generalize cN K (n + j) = a
  unfold cN; ring_z

theorem gg_conc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q r s w : R)
    (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s) (hs : YMChain.Pos K O s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (hw : K.add K.one w = K.mul r r) (hw9 : O.le (K.mul (cN K 9) w) K.one) (hQ : O.le K.zero Q)
    (hx10 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one)
    (n p r' : Nat) (hn : n = 2 * p ∨ n = 2 * p + 1)
    (h4 : O.le (K.mul (cN K 4) (K.mul (cN K n) w)) (cN K 5))
    (h3c : O.le (K.mul (cN K (n + 1)) (K.add (K.mul (cN K 2) w) (K.mul w w))) (cN K 3))
    (M : Nat) (hM : M ≤ 2 * (r' + 1) + 1)
    (hev : ∀ N, M ≤ N →
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))
            (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (VThEv.g2 K Q) N))))
    (hτ : O.le (K.mul (cN K 20000) (VGgTail.tau K Q (2 * (r' + 1) + 1))) (K.mul (K.mul w w) (K.mul w w)))
    (hg : O.le (K.mul (cN K 10) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)))) (K.mul (K.mul s s) s)) :
    O.le K.zero (VLrConc.DD K Q (gg K Q (p + 5 + (r' + 1))) w n) := by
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
  have hm := mm_le K O h1 h10 w n hwp.1 h4 hw9
  have n20 : cN K 20 ≠ K.zero := (B2Box.pos_succ K O h1 h10 19).2
  have hη : K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
      = K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1)) := by
    rw [show K.mul (cN K 20) (K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (F.inv (cN K 20)))
        = K.mul (K.mul (K.mul w w) (th3 K Q (2 * (r' + 1) + 1))) (K.mul (cN K 20) (F.inv (cN K 20))) by lib_ring, F.mul_inv _ n20]
    lib_ring
  have near := VGgNear.near_all K O h1 h10 Q w _ p (r' + 1) n hn hQ hQ1 hx0 hxw hx10 hw1 hwp hA hA1 ev0.1 hT ht hm hτ hη
  -- the variance window
  have v := VVarWin.win K O Q r s hr hrs h1 h10 hs hs9 hQ hQ1 w hw (2 * r' + 1) hg
  rw [show 2 * r' + 1 + 2 = 2 * (r' + 1) + 1 by lib_nat] at v
  have eV : VMomBd.VN K Q (2 * (r' + 1) + 1) = AltDiff.tU K (VThEv.g2 K Q) (2 * (r' + 1) + 1) :=
    VGgSplit.tU_ext K _ _ (fun c => K.mul_comm _ _) _
  rw [eV] at v
  exact VLrConc.conc K O h1 h10 Q w hz hwp hw9 n h4 h3c (gg K Q (p + 5 + (r' + 1))) _ _ _ hA.1 v.1 v.2 (R2aAbs.leq K O _ _ hη) near

#print axioms VGgConc.mm_le
#print axioms VGgConc.gg_conc

end VGgConc
