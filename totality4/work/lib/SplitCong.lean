/-
  lib/SplitCong.lean — T46 shared library (G2239, for agent1 T51/G4 (Eisenstein congruences at any level)):
  the congruence forced by a Siegel–Weil identity for two classes, with arbitrary masses and integer coefficients.
    split_gen   m₁r₁ + m₂r₂ = Ms, r₁ − r₂ = ka  ⇒  (m₁ + m₂) r₁ = Ms + m₂ka
    cong_gen    qr = As + Ba, uB = 1 + qt  ⇒  a + uAs = q(ur − ta)      (so a ≡ −uAs mod q)
    cong_two    both together: with q = m₁ + m₂, B = m₂k and uB = 1 + qt,  a + uMs = q(ur₁ − ta)
    level11     m = (3, 2), M = 12, k = 4, u = 2, t = 3:  a + 24s = 5(2r₁ − 3a), i.e. a ≡ s (mod 5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibSplitCong

theorem split_gen {m1 m2 M r1 r2 s k a : Int} (h1 : m1 * r1 + m2 * r2 = M * s) (h2 : r1 - r2 = k * a) :
    (m1 + m2) * r1 = M * s + m2 * k * a := by
  have e : (m1 + m2) * r1 = (m1 * r1 + m2 * r2) + m2 * (r1 - r2) := by lib_int
  rw [e, h1, h2]; lib_int

theorem cong_gen {q r A s B a u t : Int} (h : q * r = A * s + B * a) (hu : u * B = 1 + q * t) :
    a + u * A * s = q * (u * r - t * a) := by
  have e : q * (u * r - t * a) = u * (q * r) - q * t * a := by lib_int
  rw [e, h]
  have e2 : u * (A * s + B * a) - q * t * a = u * A * s + (u * B) * a - q * t * a := by lib_int
  rw [e2, hu]; lib_int

/-- **Eisenstein congruence from a two-class Siegel–Weil identity.** -/
theorem cong_two {m1 m2 M r1 r2 s k a u t : Int} (h1 : m1 * r1 + m2 * r2 = M * s) (h2 : r1 - r2 = k * a)
    (hu : u * (m2 * k) = 1 + (m1 + m2) * t) :
    a + u * M * s = (m1 + m2) * (u * r1 - t * a) := by
  have h := split_gen h1 h2
  have h' : (m1 + m2) * r1 = M * s + (m2 * k) * a := by
    rw [h]
  exact cong_gen h' hu

/-- **Level 11**: 3r₁ + 2r₂ = 12s, r₁ − r₂ = 4a ⇒ a + 24s = 5(2r₁ − 3a). -/
theorem level11 {r1 r2 s a : Int} (h1 : 3 * r1 + 2 * r2 = 12 * s) (h2 : r1 - r2 = 4 * a) :
    a + 2 * 12 * s = (3 + 2) * (2 * r1 - 3 * a) :=
  cong_two (u := 2) (t := 3) h1 h2 (by decide)

end LibSplitCong

#print axioms LibSplitCong.split_gen
#print axioms LibSplitCong.cong_gen
#print axioms LibSplitCong.cong_two
#print axioms LibSplitCong.level11
