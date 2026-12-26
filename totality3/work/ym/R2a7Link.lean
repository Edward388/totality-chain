/-
  ym/R2a7Link — T45, G56e-4b5 [T1] (R2a-7h): from a nonnegative certificate polynomial Φ to a nonnegative folded
  lower bound A through one RingD identity  (q + 1)·A = p·(u^a x^b L^c)·Φ.
      pw_nn, mono3_nn, link
  Lean 4 core only, no axioms.
-/
import ym.R2a7Cell
import ym.R2a7AlfE

namespace R2a7Link

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the monomial u^a·x^b·L^c in var 0, var 1, var 2 -/
def mono3 (a b c : Nat) : LibRing.E := .mul (.pow (.var 0) a) (.mul (.pow (.var 1) b) (.pow (.var 2) c))

theorem pw_nn (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) : ∀ n, O.le K.zero (LibRing.pw K a n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ (pw_nn h1 a ha n) ha

theorem mono3_nn (h1 : O.le K.zero K.one) (u x L : R) (hu : O.le K.zero u) (hx : O.le K.zero x) (hL : O.le K.zero L)
    (a b c : Nat) : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, L]) (mono3 a b c)) :=
  O.mul_nonneg _ _ (pw_nn K O h1 u hu a) (O.mul_nonneg _ _ (pw_nn K O h1 x hx b) (pw_nn K O h1 L hL c))

theorem link (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (ρ : Nat → R) (q p : Nat) (A M Φ : LibRing.E)
    (hc : RingD.check (.mul (.const (Int.ofNat (q + 1))) A) (.mul (.const (Int.ofNat p)) (.mul M Φ)) = true)
    (hM : O.le K.zero (LibRing.eval K ρ M)) (hΦ : O.le K.zero (LibRing.eval K ρ Φ)) :
    O.le K.zero (LibRing.eval K ρ A) := by
  have e := RingD.sound K ρ _ _ hc
  have nn : O.le K.zero (K.mul (cN K p) (K.mul (LibRing.eval K ρ M) (LibRing.eval K ρ Φ))) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 p) (O.mul_nonneg _ _ hM hΦ)
  have nn1 : O.le K.zero (LibRing.eval K ρ (.mul (.const (Int.ofNat p)) (.mul M Φ))) := nn
  rw [← e] at nn1
  have nn2 : O.le K.zero (K.mul (cN K (q + 1)) (LibRing.eval K ρ A)) := nn1
  exact B2Box.nn_cancel K O _ _ (R2aPos.cpos K O h1 h10 q) nn2

end R2a7Link

#print axioms R2a7Link.pw_nn
#print axioms R2a7Link.mono3_nn
#print axioms R2a7Link.link
