/-
  lang/Quat11M — T51 / G4 (b2), step (E1b-0): **the quaternion order Λ = O + Oj of B_(11,∞) = (−11, −1)_ℚ**,
  O = ℤ[θ], θ² = θ − 3, j² = −1, j α = ᾱ j. An element α + βj is a pair (α, β) of pairs of integers.
    m11            the product of O (θ² = θ − 3, as Ring11)
    qm             (α + βj)(γ + δj) = (αγ − βδ̄) + (αδ + βγ̄) j
    qn             reduced norm N α + N β (Euc11.en)
    qn_mul         N(xy) = N(x) N(y)
    qm_jm          (1 + j)(γ + δj) = Quat11J.jm-form (γ − δ̄) + (δ + γ̄) j, written out
    qc, qm_qc      conjugate ᾱ − βj and x x̄ = N(x)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc11
import lib.IntRing

namespace Quat11M

open Euc11 (en cj)

def m11 (a b : Int × Int) : Int × Int := (a.1 * b.1 - 3 * (a.2 * b.2), a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
def pa (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def ps (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)

/-- quaternion product on Λ = O + Oj. -/
def qm (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (ps (m11 x.1 y.1) (m11 x.2 (cj y.2)), pa (m11 x.1 y.2) (m11 x.2 (cj y.1)))

/-- reduced norm. -/
def qn (x : (Int × Int) × (Int × Int)) : Int := en x.1 + en x.2

/-- **the reduced norm is multiplicative.** -/
theorem qn_mul (x y : (Int × Int) × (Int × Int)) : qn (qm x y) = qn x * qn y := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := y
  show (a1 * c1 - 3 * (a2 * c2) - (b1 * (d1 + d2) - 3 * (b2 * -d2))) * (a1 * c1 - 3 * (a2 * c2) - (b1 * (d1 + d2) - 3 * (b2 * -d2))) + (a1 * c1 - 3 * (a2 * c2) - (b1 * (d1 + d2) - 3 * (b2 * -d2))) * (a1 * c2 + a2 * c1 + a2 * c2 - (b1 * -d2 + b2 * (d1 + d2) + b2 * -d2)) + 3 * ((a1 * c2 + a2 * c1 + a2 * c2 - (b1 * -d2 + b2 * (d1 + d2) + b2 * -d2)) * (a1 * c2 + a2 * c1 + a2 * c2 - (b1 * -d2 + b2 * (d1 + d2) + b2 * -d2))) + ((a1 * d1 - 3 * (a2 * d2) + (b1 * (c1 + c2) - 3 * (b2 * -c2))) * (a1 * d1 - 3 * (a2 * d2) + (b1 * (c1 + c2) - 3 * (b2 * -c2))) + (a1 * d1 - 3 * (a2 * d2) + (b1 * (c1 + c2) - 3 * (b2 * -c2))) * (a1 * d2 + a2 * d1 + a2 * d2 + (b1 * -c2 + b2 * (c1 + c2) + b2 * -c2)) + 3 * ((a1 * d2 + a2 * d1 + a2 * d2 + (b1 * -c2 + b2 * (c1 + c2) + b2 * -c2)) * (a1 * d2 + a2 * d1 + a2 * d2 + (b1 * -c2 + b2 * (c1 + c2) + b2 * -c2)))) =
      ((a1) * (a1) + (a1) * (a2) + 3 * ((a2) * (a2)) + ((b1) * (b1) + (b1) * (b2) + 3 * ((b2) * (b2)))) * ((c1) * (c1) + (c1) * (c2) + 3 * ((c2) * (c2)) + ((d1) * (d1) + (d1) * (d2) + 3 * ((d2) * (d2))))
  lib_int

/-- **(1 + j)(γ + δj) = (γ − δ̄) + (δ + γ̄)j.** -/
theorem qm_jm (g d : Int × Int) :
    qm ((1, 0), (1, 0)) (g, d) = ((g.1 - (d.1 + d.2), g.2 - -d.2), (d.1 + (g.1 + g.2), d.2 + -g.2)) := by
  show ((1 * g.1 - 3 * (0 * g.2) - (1 * (d.1 + d.2) - 3 * (0 * -d.2)), 1 * g.2 + 0 * g.1 + 0 * g.2 - (1 * -d.2 + 0 * (d.1 + d.2) + 0 * -d.2)),
      (1 * d.1 - 3 * (0 * d.2) + (1 * (g.1 + g.2) - 3 * (0 * -g.2)), 1 * d.2 + 0 * d.1 + 0 * d.2 + (1 * -g.2 + 0 * (g.1 + g.2) + 0 * -g.2))) = _
  have e1 : 1 * g.1 - 3 * (0 * g.2) - (1 * (d.1 + d.2) - 3 * (0 * -d.2)) = g.1 - (d.1 + d.2) := by lib_int
  have e2 : 1 * g.2 + 0 * g.1 + 0 * g.2 - (1 * -d.2 + 0 * (d.1 + d.2) + 0 * -d.2) = g.2 - -d.2 := by lib_int
  have e3 : 1 * d.1 - 3 * (0 * d.2) + (1 * (g.1 + g.2) - 3 * (0 * -g.2)) = d.1 + (g.1 + g.2) := by lib_int
  have e4 : 1 * d.2 + 0 * d.1 + 0 * d.2 + (1 * -g.2 + 0 * (g.1 + g.2) + 0 * -g.2) = d.2 + -g.2 := by lib_int
  rw [e1, e2, e3, e4]

/-- quaternion conjugate: conj(α + βj) = ᾱ − βj. -/
def qc (x : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) := (cj x.1, (-x.2.1, -x.2.2))

/-- **x · x̄ = N(x).** -/
theorem qm_qc (x : (Int × Int) × (Int × Int)) : qm x (qc x) = ((qn x, 0), (0, 0)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  show ((a1 * (a1 + a2) - 3 * (a2 * -a2) - (b1 * (-b1 + -b2) - 3 * (b2 * - -b2)),
        a1 * -a2 + a2 * (a1 + a2) + a2 * -a2 - (b1 * - -b2 + b2 * (-b1 + -b2) + b2 * - -b2)),
      (a1 * -b1 - 3 * (a2 * -b2) + (b1 * (a1 + a2 + -a2) - 3 * (b2 * - -a2)),
        a1 * -b2 + a2 * -b1 + a2 * -b2 + (b1 * - -a2 + b2 * (a1 + a2 + -a2) + b2 * - -a2))) =
    ((a1 * a1 + a1 * a2 + 3 * (a2 * a2) + (b1 * b1 + b1 * b2 + 3 * (b2 * b2)), 0), (0, 0))
  have e1 : a1 * (a1 + a2) - 3 * (a2 * -a2) - (b1 * (-b1 + -b2) - 3 * (b2 * - -b2)) =
      a1 * a1 + a1 * a2 + 3 * (a2 * a2) + (b1 * b1 + b1 * b2 + 3 * (b2 * b2)) := by lib_int
  have e2 : a1 * -a2 + a2 * (a1 + a2) + a2 * -a2 - (b1 * - -b2 + b2 * (-b1 + -b2) + b2 * - -b2) = 0 := by lib_int
  have e3 : a1 * -b1 - 3 * (a2 * -b2) + (b1 * (a1 + a2 + -a2) - 3 * (b2 * - -a2)) = 0 := by lib_int
  have e4 : a1 * -b2 + a2 * -b1 + a2 * -b2 + (b1 * - -a2 + b2 * (a1 + a2 + -a2) + b2 * - -a2) = 0 := by lib_int
  rw [e1, e2, e3, e4]

end Quat11M

#print axioms Quat11M.m11
#print axioms Quat11M.qm
#print axioms Quat11M.qn
#print axioms Quat11M.qn_mul
#print axioms Quat11M.qm_jm
#print axioms Quat11M.qc
#print axioms Quat11M.qm_qc
