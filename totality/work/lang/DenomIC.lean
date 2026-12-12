/-
  lang/DenomIC — denominators d = u ℓ^k (LGL P2d-0, T4, Tr23f-3g, K7c, MG9b): the ℓ-part of a denominator can be
  cleared in a ring integrally closed at ℓ. In a commutative ring R with ℓ not a zero divisor and integrally closed at
  ℓ (as in lang/SatIC), if z/(u ℓ^k) is integral, i.e.
      z^n + c_0 (u ℓ^k) z^(n−1) + … + c_(n−1) (u ℓ^k)^n = ℓ^(kn) c
  (e.g. d^n H(z/d) ≡ 0 modulo ℓ^N, N ≥ kn, for a monic H), then z ∈ ℓ^k R (denom_ic): the left side is the relation
  for z/ℓ^k with coefficients c_i u^(i+1) (SatIC.hq_absorb), so u need not be invertible.
  For a layer ℤ[y]/(G) passing Dedekind's test (lang/DedTest) this holds with ℓ = j + 2 (layer_denom): an element
  P(θ) whose quotient by d = u ℓ^k is integral (e.g. d θ_i for a conjugate θ_i = P(θ)/d) lies in ℓ^k ℤ[y]/(G).
    denom_ic, layer_denom
  Lean 4 core plus lang/SatIC, lang/DedTest; proofs by hand, no axioms.
-/
import lang.SatIC
import lang.DedTest

namespace DenomIC

open DetChain LibRing UnitNil HomVal SatIC
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)

section
variable {R : Type} (K : CRing R)

/-- **z/(u ℓ^k) integral ⇒ z ∈ ℓ^k R.** -/
theorem denom_ic (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero)
    (IC : ∀ (z c c0 : R) (cs : List R), hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c →
      Exists fun a : R => z = K.mul l a)
    (k : Nat) (u z c c0 : R) (cs : List R)
    (h : hq K z (K.mul u (pw K l k)) 0 (c0 :: cs) K.one = K.mul (pw K (pw K l k) (cs.length + 1)) c) :
    Exists fun w : R => z = K.mul (pw K l k) w := by
  rw [hq_absorb] at h
  have h' : hq K z (pw K l k) 0 (K.mul c0 (pw K u (0 + 1)) :: sc K u (0 + 1) cs) K.one
      = K.mul (pw K (pw K l k) ((sc K u (0 + 1) cs).length + 1)) c := by
    rw [len_sc]
    exact h
  exact sat_ic K l hnzd IC k z _ _ _ h'

end

/-- **in a layer passing Dedekind's test, the ℓ-part of a denominator clears.** -/
theorem layer_denom (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (g0 : Int) (gs p F : List Int) (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hD : DedTest.dedT j g0 gs p e' F = true) (k : Nat)
    (u z c c0 : QT intR intZT (g0 :: gs)) (cs : List (QT intR intZT (g0 :: gs)))
    (h : hq (qRing intR intZT (g0 :: gs)) z
        ((qRing intR intZT (g0 :: gs)).mul u (pw (qRing intR intZT (g0 :: gs))
          ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) k)) 0 (c0 :: cs) (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul (pw (qRing intR intZT (g0 :: gs))
          (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) k)
          (cs.length + 1)) c) :
    Exists fun w : QT intR intZT (g0 :: gs) =>
      z = (qRing intR intZT (g0 :: gs)).mul
        (pw (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) k) w :=
  denom_ic (qRing intR intZT (g0 :: gs)) ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1)))
    (fun x hx => ScalarQ.l_nzd (g0 :: gs) j x hx)
    (fun z c c0 cs hz => DedTest.ded_int_closed j hpr g0 gs p F e' hI hD z c c0 cs hz) k u z c c0 cs h

end DenomIC

#print axioms DenomIC.denom_ic
#print axioms DenomIC.layer_denom
