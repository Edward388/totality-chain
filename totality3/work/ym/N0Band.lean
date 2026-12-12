/-
  ym/N0Band — T45, G78m 6f-A′-1d (band step R1): lower bounds for ϑ₃ at y, y², y⁴, y⁸ in terms of u = 1 − y alone.
    sq_gap        0 ≤ y ≤ 1  ⇒  1 − y² ≤ 2(1 − y)
    th3_low_gap   1 − z ≤ v, k ≤ N  ⇒  (2k+1)(1 − k² v) ≤ ϑ₃⁽ᴺ⁾(z)
    gap4, gap8    1 − y⁴ ≤ 4(1 − y), 1 − y⁸ ≤ 8(1 − y)   (nested squares; with th3_low_gap: ϑ₃(y^{2^j}) ≥ (2k+1)(1 − 2^j k²(1 − y)))
  On the band (1 − y) ∈ [1/(4K²), 1/K²] the choice k = ⌊K/2^{j/2+1}⌋ makes every factor ≥ 3/4.
  Lean 4 core only, no axioms.
-/
import ym.ThetaLow
import ym.ThetaBound3

namespace N0Band

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- 1 − y² ≤ 2(1 − y) -/
theorem sq_gap (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    O.le (K.add K.one (K.neg (K.mul y y))) (K.mul (cN K 2) (K.add K.one (K.neg y))) := by
  apply ThetaLow.le_of_sub K O
  have h := O.mul_nonneg _ _ (AltSum.le_sub K O _ _ hy1) (AltSum.le_sub K O _ _ hy1)
  rw [show K.add (K.mul (cN K 2) (K.add K.one (K.neg y))) (K.neg (K.add K.one (K.neg (K.mul y y))))
    = K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)) by
      show K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.neg y))) (K.neg (K.add K.one (K.neg (K.mul y y)))) = _
      lib_ring]
  exact h

/-- (2k+1)(1 − k² v) ≤ ϑ₃(z) when 1 − z ≤ v -/
theorem th3_low_gap (h1 : O.le K.zero K.one) (z : R) (hz0 : O.le K.zero z) (hz1 : O.le z K.one) (v : R)
    (hv : O.le (K.add K.one (K.neg z)) v) (k N : Nat) (hk : k ≤ N) :
    O.le (K.mul (cN K (2 * k + 1)) (K.add K.one (K.neg (K.mul (cN K (k * k)) v))))
      (AltDiff.tU K (fun c => pwR K z (c * c)) N) := by
  have t := ThetaLow.th3_low K O h1 z hz0 hz1 k N hk
  apply O.le_trans _ _ _ _ t
  have m := O.mul_le_mul_right _ _ _ hv (SU2CharExp.cN_nn K O h1 (k * k))
  have d : O.le (K.add K.one (K.neg (K.mul (cN K (k * k)) v)))
      (K.add K.one (K.neg (K.mul (cN K (k * k)) (K.add K.one (K.neg z))))) := by
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.add K.one (K.neg (K.mul (cN K (k * k)) (K.add K.one (K.neg z)))))
        (K.neg (K.add K.one (K.neg (K.mul (cN K (k * k)) v))))
      = K.add (K.mul v (cN K (k * k))) (K.neg (K.mul (K.add K.one (K.neg z)) (cN K (k * k)))) by
        generalize cN K (k * k) = c; lib_ring]
    exact AltSum.le_sub K O _ _ m
  have e := O.mul_le_mul_right _ _ _ d (SU2CharExp.cN_nn K O h1 (2 * k + 1))
  rw [K.mul_comm _ (cN K (2 * k + 1)), K.mul_comm _ (cN K (2 * k + 1))] at e
  exact e

/-- 1 − y^{2^j} ≤ 2^j (1 − y), nested squares, j = 1, 2, 3 -/
theorem gap4 (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    O.le (K.add K.one (K.neg (K.mul (K.mul y y) (K.mul y y)))) (K.mul (cN K 4) (K.add K.one (K.neg y))) := by
  have q := ThetaBound3.sq_unit K O y hy0 hy1
  have g2 := sq_gap K O y hy0 hy1
  have g4 := sq_gap K O (K.mul y y) q.1 q.2
  have c2 : O.le K.zero (cN K 2) := SU2CharExp.cN_nn K O (O.le_trans _ _ _ q.1 q.2) 2
  have m := O.mul_le_mul_right _ _ _ g2 c2
  apply O.le_trans _ _ _ g4
  rw [K.mul_comm (cN K 2) (K.add K.one (K.neg (K.mul y y)))]
  apply O.le_trans _ _ _ m
  rw [show K.mul (K.mul (cN K 2) (K.add K.one (K.neg y))) (cN K 2) = K.mul (cN K 4) (K.add K.one (K.neg y)) by
    show K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.neg y))) (K.add K.one (K.add K.one K.zero))
      = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.add K.one (K.neg y))
    lib_ring]
  exact O.le_refl _

theorem gap8 (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    O.le (K.add K.one (K.neg (K.mul (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.mul y y) (K.mul y y)))))
      (K.mul (cN K 8) (K.add K.one (K.neg y))) := by
  have q := ThetaBound3.sq_unit K O y hy0 hy1
  have q4 := ThetaBound3.sq_unit K O (K.mul y y) q.1 q.2
  have g8 := sq_gap K O (K.mul (K.mul y y) (K.mul y y)) q4.1 q4.2
  have g4 := gap4 K O y hy0 hy1
  have c2 : O.le K.zero (cN K 2) := SU2CharExp.cN_nn K O (O.le_trans _ _ _ q.1 q.2) 2
  have m := O.mul_le_mul_right _ _ _ g4 c2
  apply O.le_trans _ _ _ g8
  rw [K.mul_comm (cN K 2) (K.add K.one (K.neg (K.mul (K.mul y y) (K.mul y y))))]
  apply O.le_trans _ _ _ m
  rw [show K.mul (K.mul (cN K 4) (K.add K.one (K.neg y))) (cN K 2) = K.mul (cN K 8) (K.add K.one (K.neg y)) by
    rw [show (8 : Nat) = 4 * 2 by rfl, SU2CharExp.cN_mul K 4 2]
    generalize cN K 4 = c4; generalize cN K 2 = c2; lib_ring]
  exact O.le_refl _

end N0Band

#print axioms N0Band.sq_gap
#print axioms N0Band.th3_low_gap
#print axioms N0Band.gap4
#print axioms N0Band.gap8
