/-
  ym/R7 — T45: on Z⁴ the Cauchy decay beats the shell growth: 2⁻⁷ · 3⁴ ≤ 1 (81 ≤ 128). Lean 4 core only, no axioms.
-/
import ym.Geom
import ym.ConeBound

namespace R7

open YMChain LinkIntegral Indep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem two_eq : natR K 2 = K.add K.one K.one := by
  show K.add (K.add K.zero K.one) K.one = _
  rw [K.zero_add]

/-- `h · 2 = 1` ⇒ `h^7 · 3^4 ≤ 1`. -/
theorem r7_le (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) :
    O.le (K.mul (pwR K h 7) (natR K (3 ^ 4))) K.one := by
  have m : O.le (natR K (3 ^ 4)) (natR K (2 ^ 7)) := Geom.natR_mono K O h1 _ _ (by decide)
  have a := O.mul_le_mul_right _ _ (pwR K h 7) m (AreaLower.pw_nn K O h h0 h1 7)
  rw [K.mul_comm (natR K (3 ^ 4)), K.mul_comm (natR K (2 ^ 7))] at a
  have e : K.mul (pwR K h 7) (natR K (2 ^ 7)) = K.one := by
    rw [Geom.natR_pow, two_eq, ← GKS2.pwR_mul]
    have : K.mul h (K.add K.one K.one) = K.one := by
      rw [K.distrib, K.mul_comm h K.one, K.one_mul, hh]
    rw [this]; exact LinkIntegral.pw_one' K 7
  rw [e] at a; exact a

end R7

#print axioms R7.r7_le
