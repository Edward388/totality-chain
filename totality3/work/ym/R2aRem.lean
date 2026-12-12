/-
  ym/R2aRem — T45, G56e-4b5 [T1] (R2a-3): the Boole remainder Alt_m(Δ⁸g) for g_e = P(e)·w^e·q^{e²}, P(e) = e^d,
  q = 1 − x, 0 ≤ w ≤ 1, 0 ≤ x ≤ 1:
      rem_d   |720·Alt_m(Δ⁸g)| ≤ Σ_{i<m} w^i·B_d(i)      (R2aBound.B_d, summed by R2aSumB)
  Lean 4 core only, no axioms.
-/
import ym.R2aBoole
import ym.R2aBound

namespace R2aRem

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- −B ≤ y ≤ B ⇒ 0 ≤ B -/
theorem nn_of_abs (y B : R) (h : O.le (K.neg B) y ∧ O.le y B) : O.le K.zero B := by
  have t := O.le_trans _ _ _ h.1 h.2
  rcases O.le_total K.zero B with p | p
  · exact p
  · have nb : O.le K.zero (K.neg B) := by
      have s := O.add_le_add _ _ _ _ p (O.le_refl (K.neg B))
      exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
    exact O.le_trans _ _ _ nb t

/-- 0 ≤ Z ≤ W, −B ≤ y ≤ B ⇒ −(W·B) ≤ Z·y ≤ W·B -/
theorem wt (Z W y B : R) (hZ : O.le K.zero Z) (hZW : O.le Z W) (h : O.le (K.neg B) y ∧ O.le y B) :
    O.le (K.neg (K.mul W B)) (K.mul Z y) ∧ O.le (K.mul Z y) (K.mul W B) := by
  have hB := nn_of_abs K O y B h
  have a1 := PolyMono.mul_le_left K O Z _ _ hZ h.2
  have a2 := O.mul_le_mul_right _ _ _ hZW hB
  have b1 := PolyMono.mul_le_left K O Z _ _ hZ h.1
  constructor
  · have c := R2aAbs.negle K O _ _ a2
    refine O.le_trans _ _ _ c (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) b1)
  · exact O.le_trans _ _ _ a1 a2

theorem rem1 (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (m : Nat) :
    O.le (K.neg (sumN K (fun i => K.mul (pwR K w i) (R2aBound.B1 K w x i)) m))
      (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m))
    ∧ O.le (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m))
      (sumN K (fun i => K.mul (pwR K w i) (R2aBound.B1 K w x i)) m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg x))) hx0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
  have e : K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m)
      = BooleAlt.alt K (fun i => K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i)) m := by
    unfold BooleAlt.alt
    rw [← sumN_mul]
    exact sumN_ext K _ _ (fun i => by
      show K.mul (cN K 720) (K.mul (AltSplit.sgn K i) (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i))
        = K.mul (AltSplit.sgn K i) (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i))
      generalize AltSplit.sgn K i = s
      generalize BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i = t
      lib_ring) m
  rw [e]
  refine R2aBoole.alt_abs K O _ _ (fun i => ?_) m
  show O.le (K.neg (K.mul (pwR K w i) (R2aBound.B1 K w x i))) (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i))
    ∧ O.le (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i)) (K.mul (pwR K w i) (R2aBound.B1 K w x i))
  have bd := R2aBound.bd1 K O h1 w x hw0 hw1 hx0 hx1 i
  have hw := NegBin.pw_nn K O w hw0 h1 i
  have hz1 := PolyMono.mul_le_left K O (pwR K w i) _ _ hw (BDom.pwL K O _ hq0 hq1 (i * i))
  have hz0 := O.mul_nonneg _ _ hw (NegBin.pw_nn K O _ hq0 h1 (i * i))
  have hzw : O.le (K.mul (pwR K w i) (pwR K (K.add K.one (K.neg x)) (i * i))) (pwR K w i) :=
    O.le_trans _ _ _ hz1 (N0Close.le_eq K O _ _ (by lib_ring))
  have t := wt K O _ _ _ _ hz0 hzw bd
  rw [R2aDiff.d8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i]
  refine ⟨O.le_trans _ _ _ t.1 (N0Close.le_eq K O _ _ ?_), O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t.2⟩
  · generalize R2aDiff.D8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i = D
    generalize pwR K w i = W
    generalize pwR K (K.add K.one (K.neg x)) (i * i) = Z
    lib_ring
  · generalize R2aDiff.D8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i = D
    generalize pwR K w i = W
    generalize pwR K (K.add K.one (K.neg x)) (i * i) = Z
    lib_ring

theorem rem2 (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (m : Nat) :
    O.le (K.neg (sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m))
      (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m))
    ∧ O.le (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m))
      (sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg x))) hx0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
  have e : K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m)
      = BooleAlt.alt K (fun i => K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i)) m := by
    unfold BooleAlt.alt
    rw [← sumN_mul]
    exact sumN_ext K _ _ (fun i => by
      show K.mul (cN K 720) (K.mul (AltSplit.sgn K i) (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i))
        = K.mul (AltSplit.sgn K i) (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i))
      generalize AltSplit.sgn K i = s
      generalize BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i = t
      lib_ring) m
  rw [e]
  refine R2aBoole.alt_abs K O _ _ (fun i => ?_) m
  show O.le (K.neg (K.mul (pwR K w i) (R2aBound.B2 K w x i))) (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i))
    ∧ O.le (K.mul (cN K 720) (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i)) (K.mul (pwR K w i) (R2aBound.B2 K w x i))
  have bd := R2aBound.bd2 K O h1 w x hw0 hw1 hx0 hx1 i
  have hw := NegBin.pw_nn K O w hw0 h1 i
  have hz1 := PolyMono.mul_le_left K O (pwR K w i) _ _ hw (BDom.pwL K O _ hq0 hq1 (i * i))
  have hz0 := O.mul_nonneg _ _ hw (NegBin.pw_nn K O _ hq0 h1 (i * i))
  have hzw : O.le (K.mul (pwR K w i) (pwR K (K.add K.one (K.neg x)) (i * i))) (pwR K w i) :=
    O.le_trans _ _ _ hz1 (N0Close.le_eq K O _ _ (by lib_ring))
  have t := wt K O _ _ _ _ hz0 hzw bd
  rw [R2aDiff.d8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i]
  refine ⟨O.le_trans _ _ _ t.1 (N0Close.le_eq K O _ _ ?_), O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t.2⟩
  · generalize R2aDiff.D8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i = D
    generalize pwR K w i = W
    generalize pwR K (K.add K.one (K.neg x)) (i * i) = Z
    lib_ring
  · generalize R2aDiff.D8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i = D
    generalize pwR K w i = W
    generalize pwR K (K.add K.one (K.neg x)) (i * i) = Z
    lib_ring

end R2aRem

#print axioms R2aRem.nn_of_abs
#print axioms R2aRem.wt
#print axioms R2aRem.rem1
#print axioms R2aRem.rem2
