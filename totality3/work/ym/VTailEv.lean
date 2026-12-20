/-
  ym/VTailEv — T45, G78m 6f-A′-2c: every polynomial × Gaussian tail used for the boxes is eventually below a given δ > 0:
    geo      n·(1 − Q)·Q^n ≤ 1 − Q^n
    tail_ev  **∃ M, ∀ L ≥ M, 256(L+1)⁴·Q^(L²) ≤ δ**        (0 ≤ Q < 1)
    cap      a·Q^m ≤ 256(L+1)⁴·Q^(L²) when a ≤ 256(L+1)⁴, L² ≤ m
  Lean 4 core only, no axioms.
-/
import ym.VTh4x

namespace VTailEv

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem geo (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) : ∀ n,
    O.le (K.mul (K.mul (cN K n) (K.add K.one (K.neg Q))) (pwR K Q n)) (K.add K.one (K.neg (pwR K Q n)))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.mul (K.mul K.zero _) K.one = K.add K.one (K.neg K.one)
      lib_ring)
  | n + 1 => by
    have ih := geo h1 Q hQ hQ1 n
    have a := O.mul_nonneg _ _ hQ (VHPart.le_sub K O _ _ ih)
    have d := VHPart.le_sub K O _ _ hQ1
    have p1 : O.le (pwR K Q (n + 1)) K.one := ConeBound.pw_anti K O h1 Q hQ hQ1 (n + 1) 0 (Nat.zero_le _)
    have b := O.mul_nonneg _ _ d (VHPart.le_sub K O _ _ p1)
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.add K.one (K.neg (K.mul (pwR K Q n) Q))) (K.neg (K.mul (K.mul (K.add K.one (cN K n)) (K.add K.one (K.neg Q))) (K.mul (pwR K Q n) Q)))
    show K.add (K.mul Q (K.add (K.add K.one (K.neg (pwR K Q n))) (K.neg (K.mul (K.mul (cN K n) (K.add K.one (K.neg Q))) (pwR K Q n)))))
      (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg (K.mul (pwR K Q n) Q)))) = _
    generalize pwR K Q n = p
    generalize cN K n = m
    lib_ring

theorem cap (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (L a m : Nat)
    (ha : a ≤ 256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1)))) (hm : L * L ≤ m) :
    O.le (K.mul (cN K a) (pwR K Q m)) (K.mul (cN K (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1))))) (pwR K Q (L * L))) :=
  VTh4x.le_mul2 K O _ _ _ _ (B2Box.cN_nn K O h1 a) (ThetaDup5.pw_nn K O Q hQ h1 _) (GaussMom.cN_mono K O h1 _ _ ha)
    (ConeBound.pw_anti K O h1 Q hQ hQ1 _ _ hm) (ThetaDup5.pw_nn K O Q hQ h1 _)

theorem tail_ev (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (Q : R) (hQ : O.le K.zero Q) (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (δ : R) (hδ : YMChain.Pos K O δ) :
    ∃ M, 5 ≤ M ∧ ∀ L, M ≤ L → O.le (K.mul (cN K (256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1))))) (pwR K Q (L * L))) δ := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have pa := B2Box.pos_mul K O _ _ hd (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hd hd) (B2Box.pos_mul K O _ _ hd hd))
  have pd := B2Box.pos_mul K O _ _ pa hδ
  have ⟨m, hm⟩ := harch _ (K.mul (cN K 256) (cN K 16)) pd.1 pd.2
  refine ⟨m + 5, Nat.le_add_left 5 m, fun L hL => ?_⟩
  have hm' : O.le (K.mul (cN K 256) (cN K 16)) (K.mul (cN K L) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))))) δ)) := by
    have a : O.le (K.mul (cN K 256) (cN K 16)) (K.mul (cN K m) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))))) δ)) := by
      cases O.le_total (K.mul (cN K 256) (cN K 16)) (K.mul (cN K m) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))))) δ)) with
      | inl h => exact h
      | inr h => exact absurd h hm
    exact O.le_trans _ _ _ a (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.le_trans (Nat.le_add_right m 5) hL)) pd.1)
  have hL5 : 5 ≤ L := Nat.le_trans (Nat.le_add_left 5 m) hL
  have hL1 : 1 ≤ L := Nat.le_trans (by decide) hL5
  have pn := fun n => ThetaDup5.pw_nn K O Q hQ h1 n
  -- y = L(1 − Q)Q^L ≤ 1
  have y1 : O.le (K.mul (K.mul (cN K L) (K.add K.one (K.neg Q))) (pwR K Q L)) K.one := by
    refine O.le_trans _ _ _ (geo K O h1 Q hQ hQ1 L) ?_
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (pn L) (R2aAbs.leq K O _ _ ?_)
    generalize pwR K Q L = p
    lib_ring
  have y0 : O.le K.zero (K.mul (K.mul (cN K L) (K.add K.one (K.neg Q))) (pwR K Q L)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 L) hd.1) (pn L)
  have y2 := VTh3Lo.sq_mono K O _ _ y0 y1
  have y4 := VTh3Lo.sq_mono K O _ _ (O.mul_nonneg _ _ y0 y0) y2
  have y5 := VTh4x.le_mul2 K O _ _ _ _ y0 (by rw [K.one_mul, K.one_mul]; exact h1) y1 y4 (O.mul_nonneg _ _ (O.mul_nonneg _ _ y0 y0) (O.mul_nonneg _ _ y0 y0))
  -- Q^(L²) ≤ (Q^L)^5
  have e5 : pwR K Q (L * 5) = K.mul (pwR K Q L) (K.mul (K.mul (pwR K Q L) (pwR K Q L)) (K.mul (pwR K Q L) (pwR K Q L))) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add, ← GKS.pwR_add, show L * 5 = L + (L + L + (L + L)) by lib_nat]
  have q5 := ConeBound.pw_anti K O h1 Q hQ hQ1 (L * L) (L * 5) (Nat.mul_le_mul (Nat.le_refl L) hL5)
  rw [e5] at q5
  have pL5 : YMChain.Pos K O (K.mul (cN K L) (K.mul (K.add K.one (K.neg Q)) (K.mul (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q))) (K.mul (K.add K.one (K.neg Q)) (K.add K.one (K.neg Q)))))) := by
    have ⟨l, hl⟩ := VQChunk.le_ex hL1
    have pl : YMChain.Pos K O (cN K L) := by rw [hl, Nat.add_comm]; exact B2Box.pos_succ K O h1 h10 l
    exact B2Box.pos_mul K O _ _ pl pa
  have cL : (L + 1) * (L + 1) * ((L + 1) * (L + 1)) ≤ 16 * (L * L * (L * L)) := by
    have a : L + 1 ≤ 2 * L := by rw [show 2 * L = L + L by lib_nat]; exact Nat.add_le_add_left hL1 L
    have b := Nat.mul_le_mul (Nat.mul_le_mul a a) (Nat.mul_le_mul a a)
    rw [show 2 * L * (2 * L) * (2 * L * (2 * L)) = 16 * (L * L * (L * L)) by lib_nat] at b
    exact b
  have cL' : 256 * ((L + 1) * (L + 1) * ((L + 1) * (L + 1))) ≤ 256 * (16 * (L * L * (L * L))) := Nat.mul_le_mul (Nat.le_refl 256) cL
  have c1 := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ cL') (pn (L * L))
  refine O.le_trans _ _ _ c1 ?_
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pL5
  have L4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ((O.mul_nonneg _ _ (B2Box.cN_nn K O h1 256) (B2Box.cN_nn K O h1 16))) pL5.1) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 L) (B2Box.cN_nn K O h1 L)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 L) (B2Box.cN_nn K O h1 L)))
  have t1 := O.mul_nonneg _ _ L4 (VHPart.le_sub K O _ _ q5)
  have t2 := O.mul_nonneg _ _ ((O.mul_nonneg _ _ (B2Box.cN_nn K O h1 256) (B2Box.cN_nn K O h1 16))) (VHPart.le_sub K O _ _ y5)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ t1 t2) (VHPart.le_sub K O _ _ hm')) (R2aAbs.leq K O _ _ ?_)
  rw [SU2CharExp.cN_mul K 256 (16 * (L * L * (L * L))), SU2CharExp.cN_mul K 16 (L * L * (L * L)), SU2CharExp.cN_mul K (L * L) (L * L), SU2CharExp.cN_mul K L L]
  generalize K.add K.one (K.neg Q) = a
  generalize pwR K Q (L * L) = p
  generalize pwR K Q L = q
  generalize cN K L = l
  generalize cN K 256 = c
  generalize cN K 16 = d
  ring_z

end VTailEv

#print axioms VTailEv.geo
#print axioms VTailEv.cap
#print axioms VTailEv.tail_ev
