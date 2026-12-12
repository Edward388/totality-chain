/-
  ym/N0Small — T45, G78m 6f-A′-1c: the n = 0 monotonicity sum is termwise nonnegative for small x.
  The target of 6f-A′-1 is T(x) = Σ_{j ≥ 1} [ (2j)² x^{(2j)²+2} − ((2j+1)² − 1) x^{(2j+1)²} ] ≥ 0 (R_0 ≥ R_1).
  With j = m + 1:
    pairT x m = (2m+2)² x^{(2m+2)²+2} − (2m+2)(2m+4) x^{(2m+3)²}
    half_nn     0 ≤ z + z ⇒ 0 ≤ z
    pair_small  0 ≤ x ≤ 1, 2x³ ≤ 1  ⇒  0 ≤ pairT x m      (x^{(2m+3)²} = x^{(2m+2)²+2} · x^{4m} · x³)
  So 6f-A′-1 only needs x³ > 1/2 (s = −log x < (log 2)/3 ≈ 0.231), where ThetaBound3 makes the ϑ₄ part small.
  Lean 4 core only, no axioms.
-/
import ym.ThetaBound3
import ym.HeatClass

namespace N0Small

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- (2m+2)² x^{(2m+2)²+2} − (2m+2)(2m+4) x^{(2m+3)²} -/
def pairT (x : R) (m : Nat) : R :=
  K.add (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)))
    (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x ((2 * m + 3) * (2 * m + 3)))))

/-- 0 ≤ z + z ⇒ 0 ≤ z -/
theorem half_nn (z : R) (h : O.le K.zero (K.add z z)) : O.le K.zero z := by
  cases O.le_total K.zero z with
  | inl hz => exact hz
  | inr hz =>
    have hn : O.le K.zero (K.neg z) := by
      have := AltSum.le_sub K O K.zero z hz
      rw [show K.add K.zero (K.neg z) = K.neg z by lib_ring] at this
      exact this
    have := O.add_le_add _ _ _ _ h hn
    rw [K.zero_add, show K.add (K.add z z) (K.neg z) = z by lib_ring] at this
    exact this

/-- **small x**: every pair is nonnegative when 2x³ ≤ 1 -/
theorem pair_small (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hx3 : O.le (K.add (pwR K x 3) (pwR K x 3)) K.one) (m : Nat) : O.le K.zero (pairT K x m) := by
  have hp := ThetaDup5.pw_nn K O x hx0 h1 ((2 * m + 2) * (2 * m + 2) + 2)
  have hr := ThetaDup5.pw_nn K O x hx0 h1 3
  have hq1 := HeatClass.pw_le_one K O x hx0 hx1 (4 * m)
  -- q r ≤ r
  have qr : O.le (K.mul (pwR K x (4 * m)) (pwR K x 3)) (pwR K x 3) := by
    have := O.mul_le_mul_right _ _ _ hq1 hr
    rw [K.one_mul] at this
    exact this
  have hca := SU2CharExp.cN_nn K O h1 ((2 * m + 2) * (2 * m + 4))
  have hcd := SU2CharExp.cN_nn K O h1 ((2 * m + 2) * (2 * m))
  -- 0 ≤ 1 − 2 q r
  have h12 : O.le K.zero (K.add K.one (K.neg (K.add (K.mul (pwR K x (4 * m)) (pwR K x 3)) (K.mul (pwR K x (4 * m)) (pwR K x 3))))) :=
    AltSum.le_sub K O _ _ (O.le_trans _ _ _ (O.add_le_add _ _ _ _ qr qr) hx3)
  have hz2 := O.add_le_add _ _ _ _ hcd (O.mul_nonneg _ _ hca h12)
  rw [K.zero_add] at hz2
  -- cN a + cN d = cN b + cN b
  have ecn : K.add (cN K ((2 * m + 2) * (2 * m + 4))) (cN K ((2 * m + 2) * (2 * m)))
      = K.add (cN K ((2 * m + 2) * (2 * m + 2))) (cN K ((2 * m + 2) * (2 * m + 2))) := by
    rw [← SU2Char.cN_add K, ← SU2Char.cN_add K,
      show (2 * m + 2) * (2 * m + 4) + (2 * m + 2) * (2 * m) = (2 * m + 2) * (2 * m + 2) + (2 * m + 2) * (2 * m + 2) by lib_nat]
  have hz : O.le K.zero (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
      (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (K.mul (pwR K x (4 * m)) (pwR K x 3))))) := by
    apply half_nn K O
    have e : K.add (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
          (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (K.mul (pwR K x (4 * m)) (pwR K x 3)))))
        (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
          (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (K.mul (pwR K x (4 * m)) (pwR K x 3)))))
        = K.add (cN K ((2 * m + 2) * (2 * m)))
          (K.mul (cN K ((2 * m + 2) * (2 * m + 4)))
            (K.add K.one (K.neg (K.add (K.mul (pwR K x (4 * m)) (pwR K x 3)) (K.mul (pwR K x (4 * m)) (pwR K x 3)))))) := by
      have e2 : K.add (cN K ((2 * m + 2) * (2 * m + 2))) (cN K ((2 * m + 2) * (2 * m + 2)))
          = K.add (cN K ((2 * m + 2) * (2 * m + 4))) (cN K ((2 * m + 2) * (2 * m))) := ecn.symm
      generalize cN K ((2 * m + 2) * (2 * m + 2)) = b at e2 ⊢
      generalize cN K ((2 * m + 2) * (2 * m + 4)) = a at e2 ⊢
      generalize cN K ((2 * m + 2) * (2 * m)) = d at e2 ⊢
      generalize pwR K x (4 * m) = q
      generalize pwR K x 3 = r
      have s : K.add (K.add b (K.neg (K.mul a (K.mul q r)))) (K.add b (K.neg (K.mul a (K.mul q r))))
          = K.add (K.add b b) (K.neg (K.add (K.mul a (K.mul q r)) (K.mul a (K.mul q r)))) := by lib_ring
      rw [s, e2]
      lib_ring
    rw [e]
    exact hz2
  have ep : pairT K x m = K.mul (pwR K x ((2 * m + 2) * (2 * m + 2) + 2))
      (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
        (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (K.mul (pwR K x (4 * m)) (pwR K x 3))))) := by
    show K.add (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)))
      (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x ((2 * m + 3) * (2 * m + 3))))) = _
    rw [show (2 * m + 3) * (2 * m + 3) = ((2 * m + 2) * (2 * m + 2) + 2) + (4 * m + 3) by lib_nat,
      GKS.pwR_add K x ((2 * m + 2) * (2 * m + 2) + 2) (4 * m + 3), GKS.pwR_add K x (4 * m) 3]
    generalize pwR K x ((2 * m + 2) * (2 * m + 2) + 2) = p
    generalize pwR K x (4 * m) = q
    generalize pwR K x 3 = r
    generalize cN K ((2 * m + 2) * (2 * m + 2)) = b
    generalize cN K ((2 * m + 2) * (2 * m + 4)) = a
    lib_ring
  rw [ep]
  exact O.mul_nonneg _ _ hp hz

end N0Small

#print axioms N0Small.half_nn
#print axioms N0Small.pair_small
