/-
  ym/N0Box — T45, G78m 6f-A′-1d (band step R1): Gaussian weights decay geometrically, for the box errors.
    pw_inv     0 ≤ x ≤ 1  ⇒  x^n (1 + n(1 − x)) ≤ 1
    sq_decay   0 ≤ x ≤ 1  ⇒  x^{m²} (1 + m(1 − x))^m ≤ 1
  With m(1 − x) ≥ 2 the box errors (2N+1)·2x^{(N+1)²} of ThetaDup5.dup_err are ≤ (2N+1)·2·3^{−(N+1)}.
  Lean 4 core only, no axioms.
-/
import ym.Th3Pow
import ym.HeatClass
import ym.HeatDec

namespace N0Box

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- x^n (1 + n(1 − x)) ≤ 1 -/
theorem pw_inv (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ n,
    O.le (K.mul (pwR K x n) (K.add K.one (K.mul (cN K n) (K.add K.one (K.neg x))))) K.one
  | 0 => by
    rw [show K.mul (pwR K x 0) (K.add K.one (K.mul (cN K 0) (K.add K.one (K.neg x)))) = K.one by
      show K.mul K.one (K.add K.one (K.mul K.zero (K.add K.one (K.neg x)))) = K.one
      lib_ring]
    exact O.le_refl _
  | n + 1 => by
    have ih := pw_inv h1 x hx0 hx1 n
    have u := AltSum.le_sub K O _ _ hx1
    have a := O.mul_le_mul_right _ _ _ ih hx0
    have p1 := HeatClass.pw_le_one K O x hx0 hx1 (n + 1)
    have b := O.mul_le_mul_right _ _ _ p1 u
    have c := O.add_le_add _ _ _ _ a b
    rw [show K.add (K.mul K.one x) (K.mul K.one (K.add K.one (K.neg x))) = K.one by lib_ring] at c
    apply O.le_trans _ _ _ _ c
    rw [show K.mul (pwR K x (n + 1)) (K.add K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg x))))
      = K.add (K.mul (K.mul (pwR K x n) (K.add K.one (K.mul (cN K n) (K.add K.one (K.neg x))))) x)
          (K.mul (pwR K x (n + 1)) (K.add K.one (K.neg x))) by
        show K.mul (K.mul (pwR K x n) x) (K.add K.one (K.mul (K.add K.one (cN K n)) (K.add K.one (K.neg x)))) = _
        show _ = K.add _ (K.mul (K.mul (pwR K x n) x) (K.add K.one (K.neg x)))
        generalize pwR K x n = p; generalize cN K n = c; lib_ring]
    exact O.le_refl _

/-- x^{m²} (1 + m(1 − x))^m ≤ 1 -/
theorem sq_decay (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m : Nat) :
    O.le (K.mul (pwR K x (m * m)) (pwR K (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg x)))) m)) K.one := by
  have i := pw_inv K O h1 x hx0 hx1 m
  have hp : O.le K.zero (K.mul (pwR K x m) (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg x))))) :=
    O.mul_nonneg _ _ (ThetaDup5.pw_nn K O x hx0 h1 m)
      (by have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 m) (AltSum.le_sub K O _ _ hx1))
          rw [K.zero_add] at this; exact this)
  have m1 := AreaG.pw_base_mono K O h1 _ _ hp i m
  rw [HeatDec.pw_mul_pw, Th3Pow.pw_pw K x m m] at m1
  have e : pwR K K.one m = K.one := LinkIntegral.pw_one' K m
  rw [e] at m1
  exact m1

end N0Box

#print axioms N0Box.pw_inv
#print axioms N0Box.sq_decay
