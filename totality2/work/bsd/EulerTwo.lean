/-
  bsd/EulerTwo.lean — BSD goal BB-1o (the bad prime and multiplicativity, for y^2 = x^3 - x): toward equality of the
  finite partial Euler products of L(E32, s) and of its Hecke character psi,
    ap_two        a_2(E32) = 0, so the Euler factor of E32 at the bad prime 2 is 1 (psi is 0 at the ramified prime 1 + i)
    primary_mul   a product of primary Gaussian integers is primary
    IsUnit4       the four units 1, -1, i, -i;  unit_mul: a product of two units is a unit
    Assoc         v is an associate of u (v = e u, e a unit)
    gmul_swap     (a b)(c d) = (a c)(b d)
    psi_mul       if a' is the primary associate of a and b' that of b, then a' b' is the primary associate of a b:
                  psi(a b) = psi(a) psi(b) on Gaussian integers of odd norm
  Lean 4 core plus bsd/EulerMatch, bsd/GaussPrimary. Proofs by hand (rfl for the concrete count at p = 2 and the
  sixteen unit products).
-/
import bsd.EulerMatch
import bsd.GaussPrimary

namespace EulerTwo
open Open.BSDF BB1Stmt EulerMatch LibInt

/-- **At the bad prime 2: a_2(E32) = 0.** -/
theorem ap_two : ap e32 2 = 0 := rfl

/-- **A product of primary Gaussian integers is primary.** -/
theorem primary_mul (u v : Int × Int) (hu : Primary u) (hv : Primary v) : Primary (gmul u v) := by
  obtain ⟨c1, w1, h1, s1⟩ := hu
  obtain ⟨c2, w2, h2, s2⟩ := hv
  have k := GaussPrimary.prim_mul u.1 u.2 c1 w1 v.1 v.2 c2 w2 h1 s1 h2 s2
  refine ⟨u.1 * c2 + v.1 * c1, w1 + w2 + 4 * w1 * w2 - 2 * c1 * c2, ?_, ?_⟩
  · show u.1 * v.2 + u.2 * v.1 = 2 * (u.1 * c2 + v.1 * c1)
    rw [← k.1]
    lib_int
  · show (u.1 * v.1 - u.2 * v.2) + (u.1 * v.2 + u.2 * v.1) = 1 + 4 * (w1 + w2 + 4 * w1 * w2 - 2 * c1 * c2)
    rw [← k.2]
    lib_int

/-- The four units. -/
def IsUnit4 (e : Int × Int) : Prop := e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)

/-- v is an associate of u. -/
def Assoc (u v : Int × Int) : Prop := ∃ e, IsUnit4 e ∧ v = gmul e u

theorem u1 : IsUnit4 (1, 0) := Or.inl rfl
theorem u2 : IsUnit4 (-1, 0) := Or.inr (Or.inl rfl)
theorem u3 : IsUnit4 (0, 1) := Or.inr (Or.inr (Or.inl rfl))
theorem u4 : IsUnit4 (0, -1) := Or.inr (Or.inr (Or.inr rfl))

/-- **A product of two units is a unit.** -/
theorem unit_mul (e f : Int × Int) (he : IsUnit4 e) (hf : IsUnit4 f) : IsUnit4 (gmul e f) := by
  rcases he with h | h | h | h <;> rcases hf with k | k | k | k <;> rw [h, k]
  · exact u1
  · exact u2
  · exact u3
  · exact u4
  · exact u2
  · exact u1
  · exact u4
  · exact u3
  · exact u3
  · exact u4
  · exact u2
  · exact u1
  · exact u4
  · exact u3
  · exact u1
  · exact u2

/-- **(a b)(c d) = (a c)(b d).** -/
theorem gmul_swap (a b c d : Int × Int) : gmul (gmul a b) (gmul c d) = gmul (gmul a c) (gmul b d) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  show ((a1 * b1 - a2 * b2) * (c1 * d1 - c2 * d2) - (a1 * b2 + a2 * b1) * (c1 * d2 + c2 * d1),
      (a1 * b1 - a2 * b2) * (c1 * d2 + c2 * d1) + (a1 * b2 + a2 * b1) * (c1 * d1 - c2 * d2))
    = ((a1 * c1 - a2 * c2) * (b1 * d1 - b2 * d2) - (a1 * c2 + a2 * c1) * (b1 * d2 + b2 * d1),
      (a1 * c1 - a2 * c2) * (b1 * d2 + b2 * d1) + (a1 * c2 + a2 * c1) * (b1 * d1 - b2 * d2))
  rw [show (a1 * b1 - a2 * b2) * (c1 * d1 - c2 * d2) - (a1 * b2 + a2 * b1) * (c1 * d2 + c2 * d1)
      = (a1 * c1 - a2 * c2) * (b1 * d1 - b2 * d2) - (a1 * c2 + a2 * c1) * (b1 * d2 + b2 * d1) by lib_int,
    show (a1 * b1 - a2 * b2) * (c1 * d2 + c2 * d1) + (a1 * b2 + a2 * b1) * (c1 * d1 - c2 * d2)
      = (a1 * c1 - a2 * c2) * (b1 * d2 + b2 * d1) + (a1 * c2 + a2 * c1) * (b1 * d1 - b2 * d2) by lib_int]

/-- **psi is multiplicative: primary associates multiply.** -/
theorem psi_mul (a b a' b' : Int × Int) (ha : Assoc a a' ∧ Primary a') (hb : Assoc b b' ∧ Primary b') :
    Assoc (gmul a b) (gmul a' b') ∧ Primary (gmul a' b') := by
  obtain ⟨⟨e, he, ea⟩, pa⟩ := ha
  obtain ⟨⟨f, hf, eb⟩, pb⟩ := hb
  refine ⟨⟨gmul e f, unit_mul e f he hf, ?_⟩, primary_mul a' b' pa pb⟩
  rw [ea, eb]
  exact gmul_swap e a f b

end EulerTwo

#print axioms EulerTwo.ap_two
#print axioms EulerTwo.primary_mul
#print axioms EulerTwo.IsUnit4
#print axioms EulerTwo.Assoc
#print axioms EulerTwo.u1
#print axioms EulerTwo.u2
#print axioms EulerTwo.u3
#print axioms EulerTwo.u4
#print axioms EulerTwo.unit_mul
#print axioms EulerTwo.gmul_swap
#print axioms EulerTwo.psi_mul
