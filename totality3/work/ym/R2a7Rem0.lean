/-
  ym/R2a7Rem0 — T45, G56e-4b5f (a) (4b5f-6e, e8′): the d = 0 case of R2a7Sum / R2a7Rem (weight P(e) = 1):
      eM0    D8_0(i) = M_0(i, 1 − w·q^{2i}, x)                                         (q = 1 − x)
      bi0    0 ≤ w ≤ 1, 0 ≤ x, 100x ≤ 1  ⇒  |D8_0(i)| ≤ Bd_0(i, (1 − w) + 2i·x, x)
      rem0   |Alt_m(Δ⁸g)| ≤ Σ_{i<m} w^i·q^{i²}·Bd_0(i, (1 − w) + 2i·x, x),   g_e = w^e q^{e²}
  With R2a7Rem.rem1/rem2 this bounds the Boole-8 remainder of any weight P(e) = p₀ + p₁e + p₂e².
  Lean 4 core only, no axioms.
-/
import ym.R2a7Rem
import ym.R2a7Coef0

namespace R2a7Rem0

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

set_option maxHeartbeats 0 in
theorem eM0 (w x : R) (i : Nat) : R2aDiff.D8 K (fun _ => K.one) w (K.add K.one (K.neg x)) i =
    R2a7Coef0.M0 K (cN K i) (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))) x := by
  have eY : K.add K.one (K.neg (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))))
      = K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i)) := by lib_ring
  unfold R2a7Coef0.M0 R2aDiff.D8
  dsimp only
  rw [eY]
  generalize K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i)) = y
  generalize K.add K.one (K.neg x) = q
  lib_ring

theorem bi0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (i : Nat) :
    O.le (K.neg (R2a7Coef0.Bd0 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x))
      (R2aDiff.D8 K (fun _ => K.one) w (K.add K.one (K.neg x)) i) ∧
    O.le (R2aDiff.D8 K (fun _ => K.one) w (K.add K.one (K.neg x)) i)
      (R2a7Coef0.Bd0 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x) := by
  rw [eM0 K w x i]
  have hy := R2aHelp.y_le K O h1 w x hw0 hw1 hx0 (R2a7Sum.x_le1 K O h1 x hx0 hx1) i
  have hI := BDom.cnn K O h1 i
  have ab := R2a7Coef0.abs0 K O h1 h10 (cN K i) _ x hI hy.2 hx0 hx1
  have mo := R2a7Coef0.mono0 K O h1 (cN K i) _ _ x hI hy.2 hy.1 hx0
  exact ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ mo) ab.1, O.le_trans _ _ _ ab.2 mo⟩

theorem rem0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (m : Nat) :
    O.le (K.neg (sumN K (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef0.Bd0 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m))
      (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w (K.add K.one (K.neg x))) 8) m)
    ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (R2aDiff.gq K (fun _ => K.one) w (K.add K.one (K.neg x))) 8) m)
      (sumN K (fun i => K.mul (R2a7Rem.wt K w (K.add K.one (K.neg x)) i)
        (R2a7Coef0.Bd0 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x)) m) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ (R2a7Sum.x_le1 K O h1 x hx0 hx1)
  refine R2aBoole.alt_abs K O _ _ (fun i => ?_) m
  rw [R2aDiff.d8 K (fun _ => K.one) w (K.add K.one (K.neg x)) i]
  have hz := O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 i) (AreaLower.pw_nn K O _ hq0 h1 (i * i))
  exact R2a7Coef.mabs K O _ _ _ hz (bi0 K O h1 h10 w x hw0 hw1 hx0 hx1 i)

end R2a7Rem0

#print axioms R2a7Rem0.eM0
#print axioms R2a7Rem0.bi0
#print axioms R2a7Rem0.rem0
