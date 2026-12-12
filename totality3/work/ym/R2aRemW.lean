/-
  ym/R2aRemW — T45, G56e-4b5 [T1] (R2a-6): the Boole remainder for a weight P = a·e + b·e² (a, b ≥ 0), q = 1 − x:
      remW   −(a·Σ₁ + b·Σ₂) ≤ 720·Alt_m(Δ⁸g[P]) ≤ a·Σ₁ + b·Σ₂,    Σ_d = Σ_{i<m} w^i·B_d(i)
      sumW   u¹¹·(a·Σ₁ + b·Σ₂) ≤ a·u·bnd₁ + b·bnd₂                 (u = 1 − w; R2aSumB)
  Lean 4 core only, no axioms.
-/
import ym.R2aRem
import ym.R2aSumB
import ym.R2aLin

namespace R2aRemW

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Σ_d = Σ_{i<m} w^i·B_d(i) -/
def S1 (w x : R) (m : Nat) : R := sumN K (fun i => K.mul (pwR K w i) (R2aBound.B1 K w x i)) m
def S2 (w x : R) (m : Nat) : R := sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m

theorem remW (h1 : O.le K.zero K.one) (a b w x : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (hw0 : O.le K.zero w)
    (hw1 : O.le w K.one) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m : Nat) :
    O.le (K.neg (K.add (K.mul a (S1 K w x m)) (K.mul b (S2 K w x m))))
      (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K
        (R2aDiff.gq K (fun e => K.add (K.mul a (cN K e)) (K.mul b (K.mul (cN K e) (cN K e)))) w (K.add K.one (K.neg x))) 8) m))
    ∧ O.le (K.mul (cN K 720) (BooleAlt.alt K (BooleAlt.dltK K
        (R2aDiff.gq K (fun e => K.add (K.mul a (cN K e)) (K.mul b (K.mul (cN K e) (cN K e)))) w (K.add K.one (K.neg x))) 8) m))
      (K.add (K.mul a (S1 K w x m)) (K.mul b (S2 K w x m))) := by
  have e1 : ∀ i, BooleAlt.dltK K
      (R2aDiff.gq K (fun e => K.add (K.mul a (cN K e)) (K.mul b (K.mul (cN K e) (cN K e)))) w (K.add K.one (K.neg x))) 8 i
      = K.add (K.mul a (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8 i))
          (K.mul b (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8 i)) := by
    intro i
    rw [R2aLin.dltK_congr K _ _ (fun e => R2aLin.gq_lin K a b (fun e => cN K e) (fun e => K.mul (cN K e) (cN K e)) w
      (K.add K.one (K.neg x)) e) 8 i]
    exact R2aLin.dltK_lin K a b _ _ 8 i
  rw [R2aLin.alt_congr K _ _ e1 m, R2aLin.alt_lin K a b _ _ m]
  have r1 := R2aRem.rem1 K O h1 w x hw0 hw1 hx0 hx1 m
  have r2 := R2aRem.rem2 K O h1 w x hw0 hw1 hx0 hx1 m
  have s1 := R2aHelp.scale2 K O a _ _ ha r1
  have s2 := R2aHelp.scale2 K O b _ _ hb r2
  have t := R2aHelp.add2 K O _ _ _ _ s1 s2
  unfold S1 S2
  generalize BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => cN K e) w (K.add K.one (K.neg x))) 8) m = A1 at t ⊢
  generalize BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x))) 8) m = A2 at t ⊢
  generalize sumN K (fun i => K.mul (pwR K w i) (R2aBound.B1 K w x i)) m = T1 at t ⊢
  generalize sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m = T2 at t ⊢
  constructor
  · exact O.le_trans _ _ _ t.1 (N0Close.le_eq K O _ _ (by lib_ring))
  · exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) t.2

theorem sumW (h1 : O.le K.zero K.one) (a b w x : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (hw0 : O.le K.zero w)
    (hw1 : O.le w K.one) (hx0 : O.le K.zero x) (m : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg w)) 11) (K.add (K.mul a (S1 K w x m)) (K.mul b (S2 K w x m))))
      (K.add (K.mul a (K.mul (K.add K.one (K.neg w)) (R2aSum.bnd K (K.add K.one (K.neg w)) (R2aSumB.Cs1 K w x) 0)))
        (K.mul b (R2aSum.bnd K (K.add K.one (K.neg w)) (R2aSumB.Cs2 K w x) 0))) := by
  have p1 := R2aSumB.sum1 K O h1 w x hw0 hw1 hx0 m
  have p2 := R2aSumB.sum2 K O h1 w x hw0 hw1 hx0 m
  have hu := BDom.subNN K O _ _ hw1
  have q1 := PolyMono.mul_le_left K O (K.mul a (K.add K.one (K.neg w))) _ _ (O.mul_nonneg _ _ ha hu) p1
  have q2 : O.le (K.mul b (K.mul (K.mul (pwR K (K.add K.one (K.neg w)) 10) (K.add K.one (K.neg w)))
      (sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m)))
      (K.mul b (R2aSum.bnd K (K.add K.one (K.neg w)) (R2aSumB.Cs2 K w x) 0)) :=
    PolyMono.mul_le_left K O b _ _ hb p2
  have s := O.add_le_add _ _ _ _ q1 q2
  unfold S1 S2
  show O.le (K.mul (K.mul (pwR K (K.add K.one (K.neg w)) 10) (K.add K.one (K.neg w))) _) _
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize pwR K (K.add K.one (K.neg w)) 10 = P
    generalize sumN K (fun i => K.mul (pwR K w i) (R2aBound.B1 K w x i)) m = T1
    generalize sumN K (fun i => K.mul (pwR K w i) (R2aBound.B2 K w x i)) m = T2
    lib_ring
  · lib_ring

end R2aRemW

#print axioms R2aRemW.remW
#print axioms R2aRemW.sumW
