/-
  ym/HeatStrict — T45, MK-dec step M8 (c): the strict heat row for 0 < Q ≤ 19/20.
    ff_dec, wgt2, half_sum, col   beyond five terms a diagonal at most doubles
    ce_le, co_le                  so the coefficient n in a long box is at most twice its five-term band
    bandE5, bandO5                the certified five-term bands (ym/StrictCells) with a fixed relative margin
    even_row, odd_row             the rows n = 2p, 2p + 1 for p ≤ 11, from the box estimates of ym/DiagBandE and ym/DiagBandO
    heat_strict   **2000 ε = 1:  (n+1) h(n+1) ≤ (n+2) Q^{2n+3} (1 − ε) h(n)  for all 0 < Q ≤ 19/20, all lengths M ≥ 30 and all n**
  Lean 4 core only, no axioms.
-/
import ym.StrictCells
import ym.HeatUni

namespace HeatStrict

open YMChain LinkIntegral SU2Char HeatR HeatCg HeatHalfJoin HeatLowPf DiagStep DiagBox
open VBoxRec (cc)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section decay
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
  (h19 : O.le (K.mul (cN K 20) Q) (cN K 19))

include h1 h10 hQ0 h19 in
theorem q22 : O.le (K.mul (cN K 2) (pwR K Q 22)) K.one := by
  have p := PairCert.pw_hi K O h1 Q 19 20 hQ0 h19 22
  have d : O.le (cN K (2 * 19 ^ 22)) (cN K (20 ^ 22)) := GaussMom.cN_mono K O h1 _ _ (by decide)
  have g : YMChain.Pos K O (cN K (20 ^ 22)) := by
    have e : 20 ^ 22 = (20 ^ 22 - 1) + 1 := by decide
    rw [e]
    exact B2Box.pos_succ K O h1 h10 _
  rw [SU2CharExp.cN_mul K 2 (19 ^ 22)] at d
  have a := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (UVRec.to_sub K O _ _ p)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ g
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ a (UVRec.to_sub K O _ _ d)) (R2aAbs.leq K O _ _ ?_)
  generalize cN K (20 ^ 22) = x
  generalize cN K (19 ^ 22) = y
  generalize pwR K Q 22 = z
  generalize cN K 2 = t
  lib_ring

include h1 h10 hQ0 hQ1 h19 in
/-- 10 FF(y+1) ≤ 7 FF(y) for y ≥ 5 -/
theorem ff_dec (s : Nat) : O.le (K.mul (cN K 10) (FF K Q (5 + s + 1))) (K.mul (cN K 7) (FF K Q (5 + s))) := by
  have q := q22 K O h1 h10 Q hQ0 h19
  have v := ConeBound.pw_anti K O h1 Q hQ0 hQ1 (22 + 4 * s) 22 (Nat.le_add_right _ _)
  have v2 : O.le (K.mul (cN K 2) (pwR K Q (22 + 4 * s))) K.one := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (B2Box.cN_nn K O h1 2) v) q
  have u := ThetaDup5.pw_nn K O Q hQ0 h1 (2 * (5 + s) * (5 + s))
  have cs := B2Box.cN_nn K O h1 (2 * s)
  have c12 := B2Box.cN_nn K O h1 12
  have c10 := B2Box.cN_nn K O h1 10
  have c5 := B2Box.cN_nn K O h1 5
  have a := O.mul_nonneg _ _ u (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c5 (UVRec.nn_add K O _ _ c12 cs)) (UVRec.to_sub K O _ _ v2))
    (UVRec.nn_add K O _ _ c10 (UVRec.nn_add K O _ _ cs cs)))
  unfold DiagStep.FF
  rw [show 2 * (5 + s + 1) * (5 + s + 1) = 2 * (5 + s) * (5 + s) + (22 + 4 * s) by lib_nat, GKS.pwR_add K Q _ (22 + 4 * s),
    show 2 * (5 + s + 1) = 12 + 2 * s by lib_nat]
  refine UVRec.of_cert K O _ _ _ a ?_
  rw [show 2 * (5 + s) = 10 + 2 * s by lib_nat, SU2Char.cN_add K 12, SU2Char.cN_add K 10]
  generalize pwR K Q ((10 + 2 * s) * (5 + s)) = x
  generalize pwR K Q (22 + 4 * s) = y
  generalize cN K (2 * s) = z
  unfold cN
  ring_z

include h1 h10 hQ0 hQ1 h19 in
/-- one step of a diagonal halves the weight -/
theorem wgt2 (D s : Nat) : O.le (K.mul (cN K 2) (wgt K Q (D + 2 * (5 + s + 1)) D)) (wgt K Q (D + 2 * (5 + s)) D) := by
  have a := ff_dec K O h1 h10 Q hQ0 hQ1 h19 (D + s)
  have b := ff_dec K O h1 h10 Q hQ0 hQ1 h19 s
  rw [show 5 + (D + s) = D + (5 + s) by lib_nat] at a
  have n1 := ff_nn K O h1 Q hQ0 (D + (5 + s) + 1)
  have n2 := ff_nn K O h1 Q hQ0 (D + (5 + s))
  have n3 := ff_nn K O h1 Q hQ0 (5 + s)
  have c := fun k => B2Box.cN_nn K O h1 k
  rw [wgt_ff, wgt_ff, show D + (5 + s + 1) = D + (5 + s) + 1 by lib_nat]
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 100) _ (B2Box.pos_succ K O h1 h10 99)
  have x := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ a) (O.mul_nonneg _ _ (c 7) n3)
  have y := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 10) n1) (UVRec.to_sub K O _ _ b)
  have z := O.mul_nonneg _ _ n2 n3
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ (c 2) x) (O.mul_nonneg _ _ (c 2) y)) (O.mul_nonneg _ _ (c 2) z))
    (R2aAbs.leq K O _ _ ?_)
  rw [show cN K 100 = K.mul (cN K 10) (cN K 10) from SU2CharExp.cN_mul K 10 10]
  generalize FF K Q (D + (5 + s) + 1) = A1
  generalize FF K Q (D + (5 + s)) = A0
  generalize FF K Q (5 + s + 1) = B1
  generalize FF K Q (5 + s) = B0
  unfold cN
  ring_z

end decay

theorem half_sum (w : Nat → R) (hw : ∀ t, O.le K.zero (w t)) (h : ∀ i, O.le (K.mul (cN K 2) (w (4 + i + 1))) (w (4 + i))) : ∀ r,
    O.le (K.add (QBinom.sumN K w (5 + r)) (w (4 + r))) (K.mul (cN K 2) (QBinom.sumN K w 5))
  | 0 => by
    have a := UVRec.nn_add K O _ _ (HeatLRPair.sumN_nn_lt K O w 4 (fun t _ => hw t)) (O.le_refl K.zero)
    refine UVRec.of_cert K O _ _ _ a ?_
    show K.add (K.mul (cN K 2) (K.add (QBinom.sumN K w 4) (w 4))) (K.neg (K.add (K.add (QBinom.sumN K w 4) (w 4)) (w 4))) = _
    generalize QBinom.sumN K w 4 = s
    generalize w 4 = x
    unfold cN
    ring_z
  | r + 1 => by
    have ih := half_sum w hw h r
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) (UVRec.to_sub K O _ _ (h r))) ?_
    show K.add (K.mul (cN K 2) (QBinom.sumN K w 5)) (K.neg (K.add (K.add (QBinom.sumN K w (5 + r)) (w (5 + r))) (w (4 + r + 1)))) = _
    rw [show 5 + r = 4 + r + 1 by lib_nat]
    generalize QBinom.sumN K w 5 = s
    generalize QBinom.sumN K w (4 + r + 1) = z
    generalize w (4 + r + 1) = x
    generalize w (4 + r) = y
    unfold cN
    ring_z

theorem mulS_le (X Y : R) (h : O.le X (K.mul (cN K 2) Y)) : ∀ D, O.le (mulS K D X) (K.mul (cN K 2) (mulS K D Y))
  | 0 => h
  | D + 1 => by
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ h) (UVRec.to_sub K O _ _ h)) ?_
    show K.add (K.mul (cN K 2) (K.add Y Y)) (K.neg (K.add X X)) = _
    generalize cN K 2 = t
    lib_ring

section rows
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
  (h19 : O.le (K.mul (cN K 20) Q) (cN K 19))

include h1 h10 hQ0 hQ1 h19 in
/-- **one diagonal at most doubles beyond five terms** -/
theorem col (D r e : Nat) (w : Nat → R) (hw : ∀ t, w t = wgt K Q (D + 2 * (r + 1 + t)) D) :
    O.le (mulS K D (QBinom.sumN K w (5 + e))) (K.mul (cN K 2) (mulS K D (QBinom.sumN K w 5))) := by
  have wn : ∀ t, O.le K.zero (w t) := fun t => by
    rw [hw]
    exact HeatLRPair.wgt_nn K O h1 Q hQ0 _ _ (Nat.le_add_right _ _)
  have dc : ∀ i, O.le (K.mul (cN K 2) (w (4 + i + 1))) (w (4 + i)) := fun i => by
    have a := wgt2 K O h1 h10 Q hQ0 hQ1 h19 D (r + i)
    rw [hw, hw, show r + 1 + (4 + i + 1) = 5 + (r + i) + 1 by lib_nat, show r + 1 + (4 + i) = 5 + (r + i) by lib_nat]
    exact a
  have s := half_sum K O w wn dc e
  refine mulS_le K O _ _ ?_ D
  refine O.le_trans _ _ _ (UVRec.of_cert K O _ _ _ (wn (4 + e)) ?_) s
  lib_ring

/-- the five-term band of the coefficient 2p -/
def PE5 (p : Nat) : R := QBinom.sumN K (fun c => mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) 5)) (p + 1)
/-- the five-term band of the coefficient 2p + 1 -/
def PO5 (p : Nat) : R := QBinom.sumN K (fun c => DiagBandO.SP K Q p c 5) (p + 1)

include h1 h10 hQ0 hQ1 h19 in
theorem ce_le (p d : Nat) : O.le (VBoxRec.CE K Q (2 * p + 6 + d) p) (K.mul (cN K 2) (PE5 K Q p)) := by
  unfold PE5
  rw [← QBinom.sumN_mul K (cN K 2)]
  refine DiagBandE.sum_le K O _ _ (p + 1) (fun c hc => ?_)
  obtain ⟨r, hr⟩ := VQChunk.le_ex (Nat.le_of_lt_succ hc)
  have e : 2 * p + 6 + d - (p + c) = 5 + (r + 1 + d) := by
    rw [show 2 * p + 6 + d = (p + c) + (5 + (r + 1 + d)) by rw [hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  show O.le (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (2 * p + 6 + d - (p + c)))) _
  rw [e]
  exact col K O h1 h10 Q hQ0 hQ1 h19 (2 * c) r (r + 1 + d) _ (fun t => by
    show wgt K Q (2 * p + 2 + 2 * t) (2 * c) = _
    rw [show 2 * p + 2 + 2 * t = 2 * c + 2 * (r + 1 + t) by rw [hr]; lib_nat])

include h1 h10 hQ0 hQ1 h19 in
theorem co_le (p d : Nat) : O.le (VBoxRec.CO K Q (2 * p + 7 + d) p) (K.mul (cN K 2) (PO5 K Q p)) := by
  unfold PO5
  rw [← QBinom.sumN_mul K (cN K 2)]
  refine DiagBandE.sum_le K O _ _ (p + 1) (fun c hc => ?_)
  obtain ⟨r, hr⟩ := VQChunk.le_ex (Nat.le_of_lt_succ hc)
  have e : 2 * p + 7 + d - (p + c + 1) = 5 + (r + 1 + d) := by
    rw [show 2 * p + 7 + d = (p + c + 1) + (5 + (r + 1 + d)) by rw [hr]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  show O.le (mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (2 * p + 7 + d - (p + c + 1)))) _
  rw [e]
  exact col K O h1 h10 Q hQ0 hQ1 h19 (2 * c + 1) r (r + 1 + d) _ (fun t => by
    show wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1) = _
    rw [show 2 * p + 3 + 2 * t = 2 * c + 1 + 2 * (r + 1 + t) by rw [hr]; lib_nat])

end rows

/-! ## the five-term bands as monomial sums -/

theorem s2_scale (Q : R) (k : Nat) (a e : Nat → Nat → Nat) (C T : Nat) :
    CellPoly.S2 K Q (fun c t => k * a c t) e C T = K.mul (cN K k) (CellPoly.S2 K Q a e C T) := by
  unfold CellPoly.S2
  rw [← QBinom.sumN_mul K (cN K k)]
  refine ThetaDup3.sumN_ext_lt K _ _ C (fun c _ => ?_)
  show QBinom.sumN K (fun t => K.mul (cN K (k * a c t)) (pwR K Q (e c t))) T
    = K.mul (cN K k) (QBinom.sumN K (fun t => K.mul (cN K (a c t)) (pwR K Q (e c t))) T)
  rw [← QBinom.sumN_mul K (cN K k)]
  refine ThetaDup3.sumN_ext_lt K _ _ T (fun t _ => ?_)
  show K.mul (cN K (k * a c t)) (pwR K Q (e c t)) = K.mul (cN K k) (K.mul (cN K (a c t)) (pwR K Q (e c t)))
  rw [SU2CharExp.cN_mul K k]
  lib_ring

theorem keyPE (A0 mu Cy Cb pa py pb Mx P1 : R) (H : K.mul Mx P1 = K.mul pa (K.mul py pb)) :
    K.mul A0 (K.mul pa (K.mul mu (K.mul (K.mul Cy py) (K.mul Cb pb))))
      = K.mul Mx (K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) P1) := by
  have e : K.mul Mx (K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) P1) = K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) (K.mul Mx P1) := by lib_ring
  rw [e, H]
  lib_ring

theorem termPE (Q : R) (p c t : Nat) (hc : c ≤ p) :
    K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * t) (2 * c))))
      = K.mul (pwR K Q (HeadPolyE.mE p)) (K.mul (cN K (HeadPolyE.pcE p c t)) (pwR K Q (HeadPolyE.peE p c t))) := by
  obtain ⟨r, hr⟩ := VQChunk.le_ex hc
  subst hr
  have hb : c + r + 1 + t - c = r + 1 + t := by
    rw [show c + r + 1 + t = c + (r + 1 + t) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have hP : cN K (HeadPolyE.pcE (c + r) c t) = K.mul (cN K (HeadPolyE.muN c))
      (K.mul (K.mul (cN K (2 * (c + r) + 2)) (cN K (2 * (2 * c + (r + 1 + t))))) (cN K (2 * (r + 1 + t)))) := by
    unfold HeadPolyE.pcE
    rw [hb, show c + r + 1 + t + c = 2 * c + (r + 1 + t) by lib_nat, SU2CharExp.cN_mul K (HeadPolyE.muN c),
      SU2CharExp.cN_mul K ((2 * (c + r) + 2) * (2 * (2 * c + (r + 1 + t)))),
      SU2CharExp.cN_mul K (2 * (c + r) + 2) (2 * (2 * c + (r + 1 + t)))]
  have H1 : K.mul (pwR K Q (HeadPolyE.mE (c + r))) (pwR K Q (HeadPolyE.peE (c + r) c t))
      = K.mul (pwR K Q (4 * (c + r) + 3)) (K.mul (pwR K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t))))
          (pwR K Q (2 * (r + 1 + t) * (r + 1 + t)))) := by
    rw [← DiagStep.pw_split K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t))) (2 * (r + 1 + t) * (r + 1 + t)) _ rfl,
      ← DiagStep.pw_split K Q (4 * (c + r) + 3) _ _ rfl, ← DiagStep.pw_split K Q (HeadPolyE.mE (c + r)) (HeadPolyE.peE (c + r) c t) _ rfl]
    exact congrArg (pwR K Q) (by unfold HeadPolyE.mE HeadPolyE.peE; lib_nat)
  rw [show 2 * (c + r) + 2 + 2 * t = 2 * c + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * c) (r + 1 + t),
    HeadPolyE.mu_mulS K _ c, hP]
  unfold DiagStep.FF
  exact keyPE K _ _ _ _ _ _ _ _ _ H1

theorem pe5_poly (Q : R) (p : Nat) :
    K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (PE5 K Q p))
      = K.mul (pwR K Q (HeadPolyE.mE p)) (CellPoly.S2 K Q (HeadPolyE.pcE p) (HeadPolyE.peE p) (p + 1) 5) :=
  (HeadPolyO.outer2 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3))
      (fun c => mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) 5)) (p + 1)).trans
    ((ThetaDup3.sumN_ext_lt K
      (fun c => K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) 5))))
      (fun c => QBinom.sumN K (fun t => K.mul (pwR K Q (HeadPolyE.mE p)) (K.mul (cN K (HeadPolyE.pcE p c t)) (pwR K Q (HeadPolyE.peE p c t)))) 5)
      (p + 1)
      (fun c hc => (HeadPolyO.lin2 K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (2 * c) (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) 5).trans
        (ThetaDup3.sumN_ext_lt K _ _ 5 (fun t _ => termPE K Q p c t (Nat.le_of_lt_succ hc))))).trans
    (HeadPolyO.dbl1 K (pwR K Q (HeadPolyE.mE p)) (fun c t => K.mul (cN K (HeadPolyE.pcE p c t)) (pwR K Q (HeadPolyE.peE p c t))) 5 (p + 1)))

theorem po5_poly (Q : R) (p : Nat) :
    K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (PO5 K Q p))
      = K.mul (pwR K Q (HeadPolyO.mO p)) (CellPoly.S2 K Q (HeadPolyO.pcO p) (HeadPolyO.poE p) (p + 1) 5) :=
  (HeadPolyO.outer2 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (fun c => DiagBandO.SP K Q p c 5) (p + 1)).trans
    ((ThetaDup3.sumN_ext_lt K
      (fun c => K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (DiagBandO.SP K Q p c 5)))
      (fun c => QBinom.sumN K (fun t => K.mul (pwR K Q (HeadPolyO.mO p)) (K.mul (cN K (HeadPolyO.pcO p c t)) (pwR K Q (HeadPolyO.poE p c t)))) 5)
      (p + 1)
      (fun c hc => (HeadPolyO.lin2 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (2 * c + 1) (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) 5).trans
        (ThetaDup3.sumN_ext_lt K _ _ 5 (fun t _ => HeadPolyO.termP K Q p c t (Nat.le_of_lt_succ hc))))).trans
    (HeadPolyO.dbl1 K (pwR K Q (HeadPolyO.mO p)) (fun c t => K.mul (cN K (HeadPolyO.pcO p c t)) (pwR K Q (HeadPolyO.poE p c t))) 5 (p + 1)))

/-- 999 a ≥ 1000 b ⇒ m a ≤ 1000 m (a − b) -/
theorem band_margin (M a b : R) (hM : O.le K.zero M) (h : O.le K.zero (K.add (K.mul (cN K 999) a) (K.neg (K.mul (cN K 1000) b)))) :
    O.le (K.mul M a) (K.mul (cN K 1000) (K.mul M (K.add a (K.neg b)))) := by
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hM h) ?_
  rw [show cN K 1000 = K.add K.one (cN K 999) from rfl]
  generalize cN K 999 = t
  lib_ring

theorem bandE5 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (p : Nat) (h : O.le K.zero (StrictCells.ZE K Q p)) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (PE5 K Q p))) (K.mul (cN K 1000) (DiagBandE.BandE K Q p 5)) := by
  rw [pe5_poly, HeadPolyE.bandE_poly]
  unfold StrictCells.ZE CellPoly.Z at h
  rw [s2_scale, s2_scale] at h
  exact band_margin K O _ _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _) h

theorem bandO5 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (p : Nat) (h : O.le K.zero (StrictCells.ZO K Q p)) :
    O.le (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (PO5 K Q p))) (K.mul (cN K 1000) (DiagBandO.BandO K Q p 5)) := by
  rw [po5_poly, HeadPolyO.bandO_poly]
  unfold StrictCells.ZO CellPoly.Z at h
  rw [s2_scale, s2_scale] at h
  exact band_margin K O _ _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _) h

/-! ## the rows -/

/-- the box of the row n = 2p as a sum of diagonals (every p, also p = 0) -/
theorem be_split (Q : R) (p L : Nat) :
    K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (VBoxRec.CE K Q L p))) (K.neg (K.mul (cN K (2 * p + 1)) (VBoxRec.CO K Q L p)))
      = QBinom.sumN K (fun c => DiagBandE.BoxC K Q p c (L - (p + c)) (L - (p + c + 1))) (p + 1) := by
  unfold DiagBandE.BoxC
  rw [QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul, sumN_negmul K]
  rfl

/-- from the band margin to the factor 1 − ε -/
theorem to_row (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q ε : R) (hQ : YMChain.Pos K O Q) (M n : Nat) (A B X5 B5 : R)
    (hε : K.mul (cN K 2000) ε = K.one)
    (ca : cc K Q M n = VBoxRec.four K A) (cb : cc K Q M (n + 1) = VBoxRec.four K B)
    (hA : O.le (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) A)) (K.mul (cN K 2) X5))
    (hX : O.le X5 (K.mul (cN K 1000) B5))
    (hB : O.le B5 (K.add (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) A)) (K.neg (K.mul (cN K (n + 1)) B)))) :
    HeatUni.RowE K O Q ε M n := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have kpp := kp_pos K O h1 h10 Q hQ
  have p2000 := B2Box.pos_succ K O h1 h10 1999
  have s := UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ hA) (O.mul_nonneg _ _ (c 2) (UVRec.to_sub K O _ _ hX)))
    (O.mul_nonneg _ _ (c 2000) (UVRec.to_sub K O _ _ hB))
  have g : O.le K.zero (K.add (K.mul (K.add K.one (K.neg ε)) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) A))) (K.neg (K.mul (cN K (n + 1)) B))) := by
    apply B2Box.nn_cancel K O _ _ p2000
    refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) A) = X
    generalize K.mul (cN K (n + 1)) B = Y
    rw [show K.mul (cN K 2000) (K.add (K.mul (K.add K.one (K.neg ε)) X) (K.neg Y))
      = K.add (K.add (K.mul (cN K 2000) X) (K.neg (K.mul (K.mul (cN K 2000) ε) X))) (K.neg (K.mul (cN K 2000) Y)) by lib_ring, hε,
      show cN K 2000 = K.mul (cN K 2) (cN K 1000) from SU2CharExp.cN_mul K 2 1000]
    generalize cN K 1000 = t
    generalize cN K 2 = u
    lib_ring
  unfold HeatUni.RowE
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ kpp
  refine O.le_trans _ _ _ (O.mul_nonneg _ _ (c 4) g) (R2aAbs.leq K O _ _ ?_)
  have ea : K.mul (kp K Q) (hc K Q M n) = K.mul (cN K 4) A := (cc_hc K Q M n).symm.trans ca
  have eb : K.mul (kp K Q) (hc K Q M (n + 1)) = K.mul (cN K 4) B := (cc_hc K Q M (n + 1)).symm.trans cb
  rw [show K.mul (kp K Q) (K.add (K.mul (cN K (n + 2)) (K.mul (K.mul (pwR K Q (2 * n + 3)) (K.add K.one (K.neg ε))) (hc K Q M n)))
      (K.neg (K.mul (cN K (n + 1)) (hc K Q M (n + 1)))))
    = K.add (K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (K.add K.one (K.neg ε)))) (K.mul (kp K Q) (hc K Q M n)))
      (K.neg (K.mul (cN K (n + 1)) (K.mul (kp K Q) (hc K Q M (n + 1))))) by lib_ring, ea, eb]
  generalize cN K 4 = f
  lib_ring

section rows2
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one)
  (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (ε : R) (hε : K.mul (cN K 2000) ε = K.one)

include h1 h10 hQ hQ1 h19 hε in
theorem even_row (p d : Nat) (hZ : O.le K.zero (StrictCells.ZE K Q p)) : HeatUni.RowE K O Q ε (2 * p + 6 + d) (2 * p) := by
  have m := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * p + 2)) (ThetaDup5.pw_nn K O Q hQ.1 h1 (4 * p + 3))
  have a := O.mul_nonneg _ _ m (UVRec.to_sub K O _ _ (ce_le K O h1 h10 Q hQ.1 hQ1 h19 p d))
  have b : O.le (DiagBandE.BandE K Q p 5) (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (VBoxRec.CE K Q (2 * p + 6 + d) p)))
      (K.neg (K.mul (cN K (2 * p + 1)) (VBoxRec.CO K Q (2 * p + 6 + d) p)))) := by
    rw [be_split]
    refine DiagBandE.sum_le K O _ _ (p + 1) (fun c hc => ?_)
    have hcp := Nat.le_of_lt_succ hc
    obtain ⟨r, hr⟩ := VQChunk.le_ex hcp
    have e1 : 2 * p + 6 + d - (p + c) = 5 + (r + d) + 1 := by
      rw [show 2 * p + 6 + d = (p + c) + (5 + (r + d) + 1) by rw [hr]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    have e2 : 2 * p + 6 + d - (p + c + 1) = 5 + (r + d) := by
      rw [show 2 * p + 6 + d = (p + c + 1) + (5 + (r + d)) by rw [hr]; lib_nat]
      exact LibNatSub.add_sub_l _ _
    show O.le (DiagBandE.BoxC K Q p c 5 5) (DiagBandE.BoxC K Q p c (2 * p + 6 + d - (p + c)) (2 * p + 6 + d - (p + c + 1)))
    rw [e1, e2]
    exact O.le_trans _ _ _ (DiagBandE.diag_same K O h1 h10 Q hQ.1 hQ1 h19 p c 5 hcp (Nat.le_refl 5) (r + d))
      (DiagBandE.diag_pos K O h1 Q hQ.1 p c _ _ hcp)
  refine to_row K O h1 h10 Q ε hQ _ (2 * p) (VBoxRec.CE K Q (2 * p + 6 + d) p) (VBoxRec.CO K Q (2 * p + 6 + d) p)
    (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (PE5 K Q p))) (DiagBandE.BandE K Q p 5) hε
    (VBoxRec.cc_even K Q _ p) (VBoxRec.cc_odd K Q _ p) ?_ (bandE5 K O h1 Q hQ.1 p hZ) ?_
  · rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    exact UVRec.of_cert K O _ _ _ a (by lib_ring)
  · rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    exact b

include h1 h10 hQ hQ1 h19 hε in
theorem odd_row (p d : Nat) (hZ : O.le K.zero (StrictCells.ZO K Q p)) : HeatUni.RowE K O Q ε (2 * p + 7 + d) (2 * p + 1) := by
  have m := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (2 * p + 3)) (ThetaDup5.pw_nn K O Q hQ.1 h1 (4 * p + 5))
  have a := O.mul_nonneg _ _ m (UVRec.to_sub K O _ _ (co_le K O h1 h10 Q hQ.1 hQ1 h19 p d))
  have b0 := DiagBandO.box_ge_band K O h1 h10 Q hQ.1 hQ1 h19 p (5 + d) (Nat.le_add_right 5 d)
  rw [show 2 * p + 2 + (5 + d) = 2 * p + 7 + d by lib_nat] at b0
  have b : O.le (DiagBandO.BandO K Q p 5) (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (VBoxRec.CO K Q (2 * p + 7 + d) p)))
      (K.neg (K.mul (cN K (2 * p + 2)) (VBoxRec.CE K Q (2 * p + 7 + d) (p + 1))))) :=
    O.le_trans _ _ _ (DiagBandO.band_up K O h1 h10 Q hQ.1 hQ1 h19 p d) b0
  refine to_row K O h1 h10 Q ε hQ _ (2 * p + 1) (VBoxRec.CO K Q (2 * p + 7 + d) p) (VBoxRec.CE K Q (2 * p + 7 + d) (p + 1))
    (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (PO5 K Q p))) (DiagBandO.BandO K Q p 5) hε
    (VBoxRec.cc_odd K Q _ p) (VBoxRec.cc_even K Q _ (p + 1)) ?_ (bandO5 K O h1 Q hQ.1 p hZ) ?_
  · rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    exact UVRec.of_cert K O _ _ _ a (by
      rw [show 2 * p + 1 + 2 = 2 * p + 3 from rfl]
      lib_ring)
  · rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    exact b

include h1 h10 hQ hQ1 h19 hε in
/-- **the strict heat row for 0 < Q ≤ 19/20** -/
theorem heat_strict (M : Nat) (hM : 30 ≤ M) (n : Nat) : HeatUni.RowE K O Q ε M n := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have hl : O.le (cN K 0) (K.mul (cN K 100000) Q) := O.mul_nonneg _ _ (c _) hQ.1
  have hu : O.le (K.mul (cN K 100000) Q) (cN K 95000) := by
    have a := O.mul_nonneg _ _ (c 5000) (UVRec.to_sub K O _ _ h19)
    refine UVRec.of_cert K O _ _ _ a ?_
    rw [show cN K 100000 = K.mul (cN K 5000) (cN K 20) from SU2CharExp.cN_mul K 5000 20,
      show cN K 95000 = K.mul (cN K 5000) (cN K 19) from SU2CharExp.cN_mul K 5000 19]
    generalize cN K 5000 = t
    generalize cN K 20 = u
    generalize cN K 19 = v
    lib_ring
  cases Nat.lt_or_ge n 24 with
  | inl hn =>
    cases VBoxRec.halves n with
    | inl h =>
      obtain ⟨p, hp⟩ := h
      have p11 : p ≤ 11 := by
        cases Nat.lt_or_ge 11 p with
        | inr h => exact h
        | inl h =>
          rw [hp] at hn
          exact absurd (Nat.lt_of_le_of_lt (show 24 ≤ 2 * p from Nat.mul_le_mul_left 2 h) hn) (Nat.lt_irrefl 24)
      have L6 : 2 * p + 6 ≤ M := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 p11) 6) (Nat.le_trans (by decide) hM)
      obtain ⟨d, hd⟩ := VQChunk.le_ex L6
      rw [hp, hd]
      exact even_row K O h1 h10 Q hQ hQ1 h19 ε hε p d (StrictCells.allE K O h1 h10 Q hQ.1 hl hu p p11)
    | inr h =>
      obtain ⟨p, hp⟩ := h
      have p11 : p ≤ 11 := by
        cases Nat.lt_or_ge 11 p with
        | inr h => exact h
        | inl h =>
          rw [hp] at hn
          exact absurd (Nat.lt_of_le_of_lt (show 24 ≤ 2 * p + 1 from Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.le_succ _)) hn) (Nat.lt_irrefl 24)
      have L7 : 2 * p + 7 ≤ M := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 p11) 7) (Nat.le_trans (by decide) hM)
      obtain ⟨d, hd⟩ := VQChunk.le_ex L7
      rw [hp, hd]
      exact odd_row K O h1 h10 Q hQ hQ1 h19 ε hε p d (StrictCells.allO K O h1 h10 Q hQ.1 hl hu p p11)
  | inr hn =>
    -- μ = 20 ε = 1/100
    have p2000 := B2Box.pos_succ K O h1 h10 1999
    have e0 : O.le K.zero ε := by
      apply B2Box.nn_cancel K O _ _ p2000
      rw [hε]
      exact h1
    have e2 : K.mul (cN K 100) (K.mul (cN K 20) ε) = K.one := by
      rw [← hε, show cN K 2000 = K.mul (cN K 100) (cN K 20) from SU2CharExp.cN_mul K 100 20]
      lib_ring
    have hμ := O.mul_nonneg _ _ (c 20) e0
    have dq := UVRec.to_sub K O _ _ h19
    -- 25 (1 − Q − μ) ≥ 1
    have k25 : O.le K.one (K.mul (cN K 25) (K.add (K.add K.one (K.neg Q)) (K.neg (K.mul (cN K 20) ε)))) := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O (cN K 4) _ (B2Box.pos_succ K O h1 h10 3)
      refine O.le_trans _ _ _ (O.mul_nonneg _ _ (c 5) dq) (R2aAbs.leq K O _ _ ?_)
      rw [show K.mul (cN K 4) (K.add (K.mul (cN K 25) (K.add (K.add K.one (K.neg Q)) (K.neg (K.mul (cN K 20) ε)))) (K.neg K.one))
        = K.add (K.mul (cN K 4) (K.add (K.mul (cN K 25) (K.add K.one (K.neg Q))) (K.neg K.one)))
          (K.neg (K.mul (K.mul (cN K 4) (cN K 25)) (K.mul (cN K 20) ε))) by lib_ring,
        ← SU2CharExp.cN_mul K 4 25, show 4 * 25 = 100 from rfl, e2]
      unfold cN
      ring_z
    have hμu : O.le (K.mul (cN K 20) ε) (K.add K.one (K.neg Q)) := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O (cN K 25) _ (B2Box.pos_succ K O h1 h10 24)
      exact O.le_trans _ _ _ h1 k25
    have ε1 : O.le K.zero (K.add K.one (K.neg ε)) := by
      apply B2Box.nn_cancel K O _ _ p2000
      refine O.le_trans _ _ _ (c 1999) (R2aAbs.leq K O _ _ ?_)
      rw [show K.mul (cN K 2000) (K.add K.one (K.neg ε)) = K.add (cN K 2000) (K.neg (K.mul (cN K 2000) ε)) by lib_ring, hε,
        show cN K 2000 = K.add K.one (cN K 1999) from rfl]
      generalize cN K 1999 = t
      lib_ring
    have g1 : O.le K.one (K.mul (K.add K.one (K.mul (cN K 20) ε)) (K.add K.one (K.neg ε))) := by
      have t19 : O.le K.zero (K.add (cN K 19) (K.neg (K.mul (cN K 20) ε))) := by
        apply B2Box.nn_cancel K O (cN K 100) _ (B2Box.pos_succ K O h1 h10 99)
        refine O.le_trans _ _ _ (c 1899) (R2aAbs.leq K O _ _ ?_)
        rw [show K.mul (cN K 100) (K.add (cN K 19) (K.neg (K.mul (cN K 20) ε)))
          = K.add (K.mul (cN K 100) (cN K 19)) (K.neg (K.mul (cN K 100) (K.mul (cN K 20) ε))) by lib_ring, e2,
          ← SU2CharExp.cN_mul K 100 19, show cN K (100 * 19) = K.add K.one (cN K 1899) from rfl]
        generalize cN K 1899 = t
        lib_ring
      refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ e0 t19) ?_
      rw [show cN K 20 = K.add K.one (cN K 19) from rfl]
      generalize cN K 19 = t
      lib_ring
    have kn : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg (K.mul (cN K 20) ε)))) :=
      O.le_trans _ _ _ k25 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hn)) (UVRec.to_sub K O _ _ hμu))
    refine HeatUni.row_mid' K O h1 h10 Q ε (K.mul (cN K 20) ε) hQ hQ1 M n hμ hμu kn g1 ε1 ?_
    have t := VBoxRec.cc_nn K O h1 Q hQ.1 M (n + 1)
    rw [cc_hc] at t
    exact B2Box.nn_cancel K O _ _ (kp_pos K O h1 h10 Q hQ) t

end rows2

end HeatStrict

#print axioms HeatStrict.q22
#print axioms HeatStrict.ff_dec
#print axioms HeatStrict.wgt2
#print axioms HeatStrict.half_sum
#print axioms HeatStrict.mulS_le
#print axioms HeatStrict.col
#print axioms HeatStrict.ce_le
#print axioms HeatStrict.co_le
#print axioms HeatStrict.s2_scale
#print axioms HeatStrict.termPE
#print axioms HeatStrict.pe5_poly
#print axioms HeatStrict.po5_poly
#print axioms HeatStrict.band_margin
#print axioms HeatStrict.bandE5
#print axioms HeatStrict.bandO5
#print axioms HeatStrict.be_split
#print axioms HeatStrict.to_row
#print axioms HeatStrict.even_row
#print axioms HeatStrict.odd_row
#print axioms HeatStrict.heat_strict
