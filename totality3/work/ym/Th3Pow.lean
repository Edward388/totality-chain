/-
  ym/Th3Pow — T45, G78m 6f-A′-1d: a sharper elementary lower bound for ϑ₃ (and for Gaussian weights).
    pw_pw     (y^a)^b = y^{ab}
    sq_low    0 ≤ y ≤ 1, k(1 − y) ≤ 1  ⇒  (1 − k(1 − y))^k ≤ y^{k²}          (Bernoulli inside, base monotone outside)
    tU_upto   termwise ≤ for c ≤ N ⇒ U_N ≤ U_N
    th3_pow   N(1 − y) ≤ 1  ⇒  U_N((1 − c(1 − y))^c) ≤ ϑ₃⁽ᴺ⁾(y)
  Numerically U_N((1 − c u)^c) with N = ⌊1/u⌋ is 92–98 % of ϑ₃ for s = −log y ∈ [0.005, 0.23]
  (ThetaLow.th3_low gives ≈ 43 %), which is what the size comparison of 6f-A′-1 needs.
  Lean 4 core only, no axioms.
-/
import ym.ThetaLow
import ym.AreaG
import ym.GKS

namespace Th3Pow

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- (y^a)^b = y^{ab} -/
theorem pw_pw (y : R) (a : Nat) : ∀ b, pwR K (pwR K y a) b = pwR K y (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (pwR K (pwR K y a) b) (pwR K y a) = pwR K y (a * b + a)
    rw [pw_pw y a b, GKS.pwR_add K y (a * b) a]

/-- **(1 − k(1 − y))^k ≤ y^{k²}** -/
theorem sq_low (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k : Nat)
    (hk : O.le K.zero (K.add K.one (K.neg (K.mul (cN K k) (K.add K.one (K.neg y)))))) :
    O.le (pwR K (K.add K.one (K.neg (K.mul (cN K k) (K.add K.one (K.neg y))))) k) (pwR K y (k * k)) := by
  have b := ThetaLow.bern K O h1 y hy0 hy1 k
  have m := AreaG.pw_base_mono K O h1 _ _ hk b k
  rw [pw_pw K y k k] at m
  exact m

/-- termwise ≤ on c ≤ N ⇒ U_N ≤ U_N -/
theorem tU_upto (h1 : O.le K.zero K.one) (f g : Nat → R) : ∀ N, (∀ c, c ≤ N → O.le (f c) (g c)) →
    O.le (AltDiff.tU K f N) (AltDiff.tU K g N)
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => by
    have t := ThetaDup5.two_nn K O h1
    have ih := tU_upto h1 f g N (fun c hc => h c (Nat.le_succ_of_le hc))
    have m := O.mul_le_mul_right _ _ _ (h (N + 1) (Nat.le_refl _)) t
    rw [K.mul_comm (f (N + 1)), K.mul_comm (g (N + 1))] at m
    exact O.add_le_add _ _ _ _ ih m

/-- **ϑ₃ ≥ U_N((1 − c(1 − y))^c)** when N(1 − y) ≤ 1 -/
theorem th3_pow (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat)
    (hN : O.le K.zero (K.add K.one (K.neg (K.mul (cN K N) (K.add K.one (K.neg y)))))) :
    O.le (AltDiff.tU K (fun c => pwR K (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y))))) c) N)
      (AltDiff.tU K (fun c => pwR K y (c * c)) N) := by
  have hu : O.le K.zero (K.add K.one (K.neg y)) := AltSum.le_sub K O _ _ hy1
  have key : ∀ c, c ≤ N → O.le (pwR K (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y))))) c) (pwR K y (c * c)) := by
    intro c hc
    apply sq_low K O h1 y hy0 hy1 c
    have m := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 c N hc) hu
    apply O.le_trans _ _ _ hN
    apply ThetaLow.le_of_sub K O
    rw [show K.add (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y)))))
        (K.neg (K.add K.one (K.neg (K.mul (cN K N) (K.add K.one (K.neg y))))))
      = K.add (K.mul (cN K N) (K.add K.one (K.neg y))) (K.neg (K.mul (cN K c) (K.add K.one (K.neg y)))) by lib_ring]
    exact AltSum.le_sub K O _ _ m
  exact tU_upto K O h1 _ _ N key

end Th3Pow

#print axioms Th3Pow.pw_pw
#print axioms Th3Pow.sq_low
#print axioms Th3Pow.tU_upto
#print axioms Th3Pow.th3_pow
