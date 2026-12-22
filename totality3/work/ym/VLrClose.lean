/-
  ym/VLrClose — T45, G78m 6f-A′-2c, 6f-A′-2f closed: heat-lr for 19/20 ≤ Q < 1, and with HeatLRHead for every 0 < Q < 1.
    par_cx      the parameters r = 1/Q, s = r − 1, w = r² − 1 of VLrBaseB.Cx from 19 ≤ 20Q, Q < 1
    cross       a crossover index k with k(1 − Q) ≤ 1 ≤ (k + 1)(1 − Q)
    wd_ev       the window facts Wd hold for every r' ≥ R0 (VThEv.th_ev, VTailEv.tail_ev)
    tt_ev       **∃ J, ∀ L ≥ J, ∀ n, 0 ≤ TT(cc_L)(n)** (VLrBoxT.box_tt)
    upper_close (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L) for n ≥ 1 and every L (VBoxAll with VUDecAll.dec)
    lr_upper_all5   **LRat (C(hH Q, L)) K_Q n for every 0 < Q < 1, every n and every truncation length L**
  Hypotheses on the ordered field: Archimedean, and a = 0 or a ≠ 0 decided (hdec, as in VUDecAll.dec).
  Lean 4 core only, no axioms.
-/
import ym.VLrBoxT
import ym.VBoxAll
import ym.VUDecAll
import ym.HeatLRHead

namespace VLrClose

open YMChain LinkIntegral SU2Char VLrRec VBoxRec VLrBaseB

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem par_cx (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (F : OField.OF K O) (Q : R) (hQ : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (h19 : O.le (cN K 19) (K.mul (cN K 20) Q)) :
    Cx K O Q (F.inv Q) (K.add (F.inv Q) (K.neg K.one)) (K.add (K.mul (F.inv Q) (F.inv Q)) (K.neg K.one)) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have er := F.mul_inv Q hQne
  have rp : YMChain.Pos K O (F.inv Q) := ⟨F.inv_pos Q hQ hQne, OField.inv_ne K O F Q hQne h10⟩
  generalize F.inv Q = r at er rp ⊢
  have es : K.add r (K.neg K.one) = K.mul r (K.add K.one (K.neg Q)) := by
    rw [show K.mul r (K.add K.one (K.neg Q)) = K.add r (K.neg (K.mul Q r)) by lib_ring, er]
  have s0 : YMChain.Pos K O (K.add r (K.neg K.one)) := by
    rw [es]; exact B2Box.pos_mul K O _ _ rp hd
  have u : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 19) (K.add r (K.neg K.one))))) := by
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ rp.1 (VHPart.le_sub K O _ _ h19)) (R2aAbs.leq K O _ _ ?_)
    rw [show K.mul r (K.add (K.mul (cN K 20) Q) (K.neg (cN K 19))) = K.add (K.mul (cN K 20) (K.mul Q r)) (K.neg (K.mul (cN K 19) r)) by lib_ring, er]
    unfold cN
    ring_z
  have q2 := VHPart.le_sub K O _ _ h19
  refine ⟨er, by lib_ring, s0, ?_, by lib_ring, ?_, hQ, ?_⟩
  · refine VGgCore.lby K O _ _ _ (HeatGoodL.add_nn K O _ _ u (O.mul_nonneg _ _ (c 10) s0.1)) ?_
    unfold cN
    ring_z
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 361) _ (B2Box.pos_succ K O h1 h10 360)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ u (HeatGoodL.add_nn K O _ _ (c 351) (O.mul_nonneg _ _ (c 171) s0.1))) (c 10))
      (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z
  · apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 2) _ (B2Box.pos_succ K O h1 h10 1)
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ h1 hQ) q2) hd.1) (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z

theorem cross (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (δ : R) : ∀ N, O.le K.one (K.mul (cN K N) δ) →
    ∃ k, O.le (K.mul (cN K k) δ) K.one ∧ O.le K.one (K.mul (cN K (k + 1)) δ)
  | 0, h => absurd (O.le_antisymm _ _ (O.le_trans _ _ _ h (R2aAbs.leq K O _ _ (by show K.mul K.zero δ = K.zero; lib_ring))) h1) h10
  | N + 1, h => by
    cases O.le_total (K.mul (cN K N) δ) K.one with
    | inl a => exact ⟨N, a, h⟩
    | inr a => exact cross h1 h10 δ N a

section ev
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O) (Q : R)
  (hd : YMChain.Pos K O (K.add K.one (K.neg Q)))

include h1 h10 harch F hd in
/-- the window facts hold from some box on -/
theorem wd_ev (r s w : R) (C : Cx K O Q r s w) : ∃ R0, ∀ r', R0 ≤ r' → Wd K O Q s w r' := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have hwp := (ctx K O h1 h10 Q r s w C).2.2.2.2.1
  have p6 := B2Box.pos_succ K O h1 h10 59999
  have p10 := B2Box.pos_succ K O h1 h10 9
  have w4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hwp hwp) (B2Box.pos_mul K O _ _ hwp hwp)
  have s3 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ C.hs C.hs) C.hs
  have i6 : YMChain.Pos K O (F.inv (cN K 60000)) := ⟨F.inv_pos _ p6.1 p6.2, OField.inv_ne K O F _ p6.2 h10⟩
  have i10 : YMChain.Pos K O (F.inv (cN K 10)) := ⟨F.inv_pos _ p10.1 p10.2, OField.inv_ne K O F _ p10.2 h10⟩
  obtain ⟨M1, _, H1⟩ := VThEv.th_ev K O h1 h10 Q C.hQ harch F hd C.hx10
  obtain ⟨M2, _, H2⟩ := VTailEv.tail_ev K O h1 h10 harch Q C.hQ hd _ (B2Box.pos_mul K O _ _ w4 i6)
  obtain ⟨M3, _, H3⟩ := VTailEv.tail_ev K O h1 h10 harch Q C.hQ hd _ (B2Box.pos_mul K O _ _ s3 i10)
  have sc : ∀ a T X : R, YMChain.Pos K O a → O.le T (K.mul X (F.inv a)) → O.le (K.mul a T) X := fun a T X ha h => by
    have m := O.mul_le_mul_right _ _ _ h ha.1
    have e := F.mul_inv a ha.2
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_))
    rw [show K.mul (K.mul X (F.inv a)) a = K.mul X (K.mul a (F.inv a)) by lib_ring, e]
    lib_ring
  refine ⟨M1 + M2 + M3, fun r' hr' => ?_⟩
  have g1 : M1 ≤ r' := Nat.le_trans (Nat.le_trans (Nat.le_add_right M1 M2) (Nat.le_add_right _ M3)) hr'
  have g2 : M2 ≤ r' := Nat.le_trans (Nat.le_trans (Nat.le_add_left M2 M1) (Nat.le_add_right _ M3)) hr'
  have g3 : M3 ≤ r' := Nat.le_trans (Nat.le_add_left M3 (M1 + M2)) hr'
  have up : r' ≤ 2 * (r' + 1) + 1 := by
    rw [show 2 * (r' + 1) + 1 = r' + (r' + 3) by lib_nat]; exact Nat.le_add_right _ _
  have up2 : r' ≤ 2 * r' + 1 + 1 := by
    rw [show 2 * r' + 1 + 1 = r' + (r' + 2) by lib_nat]; exact Nat.le_add_right _ _
  refine ⟨fun N hN => H1 N (Nat.le_trans (Nat.le_trans g1 up) hN), ?_, ?_⟩
  · exact sc _ _ _ p6 (H2 _ (Nat.le_trans g2 up))
  · have t := VTailEv.cap K O h1 Q C.hQ hQ1 (2 * r' + 1 + 1) 1 ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) (VGgTail.one_le _) (Nat.le_refl _)
    have e : K.mul (cN K 1) (pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1))) = pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) := by
      show K.mul (K.add K.one K.zero) _ = _
      generalize pwR K Q ((2 * r' + 1 + 1) * (2 * r' + 1 + 1)) = p
      lib_ring
    rw [e] at t
    exact sc _ _ _ p10 (O.le_trans _ _ _ t (H3 _ (Nat.le_trans g3 up2)))

include h1 h10 harch F hd in
/-- **TT ≥ 0 for every n in every large box** -/
theorem tt_ev (hQ : O.le K.zero Q) (hQne : Q ≠ K.zero) (h19 : O.le (cN K 19) (K.mul (cN K 20) Q)) :
    ∃ J, ∀ L, J ≤ L → ∀ n, O.le K.zero (TT K Q (cc K Q L) n) := by
  have C := par_cx K O h1 h10 F Q hQ hQne hd h19
  obtain ⟨R0, W⟩ := wd_ev K O h1 h10 harch F Q hd _ _ _ C
  obtain ⟨N, hN⟩ := harch _ K.one hd.1 hd.2
  have hN' : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q))) := by
    cases O.le_total K.one (K.mul (cN K N) (K.add K.one (K.neg Q))) with
    | inl a => exact a
    | inr a => exact absurd a hN
  obtain ⟨k, k1, k2⟩ := cross K O h1 h10 _ N hN'
  exact ⟨k + 7 + R0, fun L hL n => VLrBoxT.box_tt K O h1 h10 F Q _ _ _ C R0 W k k1 k2 L hL n⟩
end ev

section fin
open HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

theorem upper_close (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O)
    (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg Q)))
    (h19 : O.le (cN K 19) (K.mul (cN K 20) Q)) (n L : Nat) (hn : 1 ≤ n) :
    O.le (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have y0 := ThetaDup5.pw_nn K O Q hQ0 h1 2
  have y1 := Tail.pw_le_one K O h1 Q hQ0 hQ1 2
  have hc : K.add K.one (K.neg (pwR K Q 2)) ≠ K.zero := by
    have e : K.add K.one (K.neg (pwR K Q 2)) = K.add (K.mul Q (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q)) := by
      show K.add K.one (K.neg (K.mul (K.mul K.one Q) Q)) = _
      lib_ring
    rw [e]
    exact DiagRho.add_ne K O _ _ (O.mul_nonneg _ _ hQ0 hd.1) hd.1 hd.2
  have H := VBoxAll.uv K O h1 h10 hdec harch Q hQ0 hQn y1 hc (fun p j =>
    VUDecAll.dec K O F h1 h10 hdec harch (pwR K Q 2) (ThetaDup5.pw_nn K O _ y0 h1 2) (Tail.pw_le_one K O h1 _ y0 y1 2) p j)
  obtain ⟨J, hJ⟩ := tt_ev K O h1 h10 harch F Q hd hQ0 hQn h19
  have p4 := B2Box.pos_succ K O h1 h10 3
  have qq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have qqn : K.mul Q Q ≠ K.zero := nz_mul K O Q Q hQ0 hQ0 hQn hQn
  have q2 : pwR K (K.mul Q Q) 2 = K.mul (K.mul K.one (K.mul Q Q)) (K.mul Q Q) := rfl
  have c4 := N0CellD.one_le_cN K O h1 4 (by decide)
  have c4n := N0CellD.ne_of_one_le K O h1 h10 _ c4
  have c0 : O.le K.zero (K.mul (cN K 4) (pwR K (K.mul Q Q) 2)) :=
    O.mul_nonneg _ _ (O.le_trans _ _ _ h1 c4) (ThetaDup5.pw_nn K O _ qq0 h1 2)
  have cn : K.mul (cN K 4) (pwR K (K.mul Q Q) 2) ≠ K.zero := by
    rw [q2, K.one_mul]
    exact nz_mul K O _ _ (O.le_trans _ _ _ h1 c4) (O.mul_nonneg _ _ qq0 qq0) c4n (nz_mul K O _ _ qq0 qq0 qqn qqn)
  obtain ⟨p, hp | hp⟩ := HeatLR7.parity n
  · subst hp
    cases p with
    | zero => exact absurd hn (by decide)
    | succ q =>
      have hB : ∀ d, O.le K.zero (DiagBox.BoxE K Q q (J + d)) := fun d => by
        have t := hJ (J + d) (Nat.le_add_right _ _) (2 * (q + 1))
        rw [boxE_tt] at t
        exact B2Box.nn_cancel K O _ _ p4 t
      have h := VBoxAll.lr_even_all K O h1 h10 Q hQ0 hQn H q J hB L
      rw [c_eq K, c_eq K] at h
      rw [show 2 * (2 * (q + 1)) + 3 = 4 * (q + 1) + 3 by lib_nat]
      apply O.pos_cancel _ _ _ c0 cn
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
      · generalize C K (hH K Q) L (2 * (q + 1) + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
        generalize cN K 4 = d; generalize cN K (2 * (q + 1) + 1) = b; lib_ring
      · generalize C K (hH K Q) L (2 * (q + 1)) = a; generalize pwR K Q (4 * (q + 1) + 3) = u
        generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * (q + 1) + 2) = b; lib_ring
  · subst hp
    have hB : ∀ d, O.le K.zero (DiagOddBox.BoxO K Q p (J + d)) := fun d => by
      have t := hJ (J + d) (Nat.le_add_right _ _) (2 * p + 1)
      rw [boxO_tt] at t
      exact B2Box.nn_cancel K O _ _ p4 t
    have h := VBoxAll.lr_odd_all K O h1 h10 Q hQ0 hQn hQ1 H p J hB L
    rw [c_eq K, c_eq K] at h
    have h' : O.le (K.mul (cN K (2 * p + 1 + 1)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) L (2 * p + 1 + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 1 + 2)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (C K (hH K Q) L (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := h
    rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h' (N0Close.le_eq K O _ _ ?_))
    · generalize C K (hH K Q) L (2 * p + 1 + 1) = a; generalize pwR K (K.mul Q Q) 2 = w
      generalize cN K 4 = d; generalize cN K (2 * p + 1 + 1) = b; lib_ring
    · generalize C K (hH K Q) L (2 * p + 1) = a; generalize pwR K Q (4 * p + 5) = u
      generalize pwR K (K.mul Q Q) 2 = w; generalize cN K 4 = d; generalize cN K (2 * p + 1 + 2) = b; lib_ring

/-- **heat-lr for every 0 < Q < 1, every n and every truncation length L** -/
theorem lr_upper_all5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O)
    (Q : R) (hQ0 : O.le K.zero Q) (hQn : Q ≠ K.zero) (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (n L : Nat) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  cases O.le_total (K.mul (cN K 20) Q) (cN K 19) with
  | inl h19 => exact HeatLRHead.lr_upper_all4 K O h1 h10 Q hQ0 hQ1 hQn h19 n L
  | inr h19 =>
    cases n with
    | zero =>
      obtain ⟨N, hN⟩ := harch _ K.one hd.1 hd.2
      have hN' : O.le K.one (K.mul (cN K N) (K.add K.one (K.neg Q))) := by
        cases O.le_total K.one (K.mul (cN K N) (K.add K.one (K.neg Q))) with
        | inl a => exact a
        | inr a => exact absurd a hN
      exact HeatLRAll.lr_upper_all3 K O h1 h10 Q hQ0 hQ1 hQn 0 L (Or.inr (Or.inr (Or.inr ⟨rfl, N, hN'⟩)))
    | succ m =>
      unfold DecLR.LRat HeatLRUpperK.kQ
      have u := upper_close K O h1 h10 hdec harch F Q hQ0 hQn hd h19 (m + 1) L (Nat.succ_le_succ (Nat.zero_le m))
      generalize m + 1 = n at u ⊢
      have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
      have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
      have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
      rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
      rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
          = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
        show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
          = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
      exact v
end fin

#print axioms VLrClose.par_cx
#print axioms VLrClose.cross
#print axioms VLrClose.wd_ev
#print axioms VLrClose.tt_ev
#print axioms VLrClose.upper_close
#print axioms VLrClose.lr_upper_all5

end VLrClose
