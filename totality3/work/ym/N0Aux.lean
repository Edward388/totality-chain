/-
  ym/N0Aux — T45, G78m 6f-A′-1d (band step R1): two comparison facts that remove every ϑ₃ upper bound
  from the size comparison.
    th3_sq_le   0 ≤ y ≤ 1  ⇒  ϑ₃⁽ᴺ⁾(y²) ≤ ϑ₃⁽ᴺ⁾(y)
    mom_eq      U_N(c² y^{c²}) = V_N(y)  (GaussVar.V)
    mom_le      (1 − y²) U_N(c² y^{c²}) ≤ ϑ₃⁽ᴺ⁾(y)          (GaussVar.var_le, boundary ≥ 0)
  Lean 4 core only, no axioms.
-/
import ym.Th3Pow
import ym.GaussVar
import ym.ThetaBound3

namespace N0Aux

open YMChain LinkIntegral SU2Char GaussVar

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- ϑ₃(y²) ≤ ϑ₃(y) -/
theorem th3_sq_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (AltDiff.tU K (fun c => pwR K (K.mul y y) (c * c)) N) (AltDiff.tU K (fun c => pwR K y (c * c)) N) := by
  apply Th3Pow.tU_upto K O h1
  intro c _
  show O.le (pwR K (K.mul y y) (c * c)) (pwR K y (c * c))
  rw [ThetaBound.pw_sq K y (c * c)]
  exact ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (by
    rw [show 2 * (c * c) = c * c + c * c by lib_nat]; exact Nat.le_add_right _ _)

/-- U_N(c² y^{c²}) = V_N(y) -/
theorem mom_eq (y : R) : ∀ N, AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N = V K y N
  | 0 => by
    show K.mul (cN K (0 * 0)) (pwR K y (0 * 0)) = K.zero
    show K.mul K.zero (pwR K y (0 * 0)) = K.zero
    generalize pwR K y (0 * 0) = p
    lib_ring
  | N + 1 => by
    show K.add (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N)
        (K.mul (AltDiff.two K) (K.mul (cN K ((N + 1) * (N + 1))) (pwR K y ((N + 1) * (N + 1)))))
      = K.add (V K y N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1))) (pwR K y ((N + 1) * (N + 1)))))
    rw [mom_eq y N, SU2CharExp.cN_mul K (N + 1) (N + 1)]

/-- (1 − y²) U_N(c² y^{c²}) ≤ ϑ₃⁽ᴺ⁾(y) -/
theorem mom_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.mul (K.add K.one (K.neg (K.mul y y))) (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N))
      (AltDiff.tU K (fun c => pwR K y (c * c)) N) := by
  rw [mom_eq K y N]
  have v := var_le K O h1 y hy0 hy1 N
  have b1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (N + 1)) (ThetaDup5.pw_nn K O y hy0 h1 (N * N))
  have b2 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 N) (ThetaDup5.pw_nn K O y hy0 h1 ((N + 1) * (N + 1)))
  have bb := O.add_le_add _ _ _ _ b1 b2
  rw [K.zero_add] at bb
  have t := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N))) bb
  rw [show K.add (K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N)) K.zero
    = K.mul (K.add K.one (K.neg (K.mul y y))) (V K y N) by lib_ring] at t
  exact O.le_trans _ _ _ t v

end N0Aux

#print axioms N0Aux.th3_sq_le
#print axioms N0Aux.mom_eq
#print axioms N0Aux.mom_le
