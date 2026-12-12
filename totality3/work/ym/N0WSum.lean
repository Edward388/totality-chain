/-
  ym/N0WSum — T45, G78m 6f-A′-1d: the slack sum W dominates the sum of the Bernoulli lower bounds of its terms.
    wlow x M   = (M+1)(1 − x²)(1 − x)² (1 − (M² + 2M)(1 − x)) oddSq M
    Wlow x N   = Σ_{M<N} wlow x M
    W_ge_low   Wlow x N ≤ W x N        (N0WLow.wl_low termwise)
  Lean 4 core only, no axioms.
-/
import ym.N0WLow

namespace N0WSum

open YMChain LinkIntegral SU2Char GaussVar2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def wlow (x : R) (M : Nat) : R :=
  K.mul (cN K (M + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
    (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))
      (K.mul (K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x))))) (oddSq K M))))

def Wlow (x : R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (Wlow x N) (wlow K x N)

theorem W_ge_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ N,
    O.le (Wlow K x N) (W K x N)
  | 0 => O.le_refl _
  | N + 1 => O.add_le_add _ _ _ _ (W_ge_low h1 x hx0 hx1 N) (N0WLow.wl_low K O h1 x hx0 hx1 N)

end N0WSum

#print axioms N0WSum.W_ge_low
