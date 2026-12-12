/-
  lib/LegTern2.lean — T46 shared library (G2143, for agent2 G289f-4h-8 at large primes): the second ternary case,
  p dividing two coefficients: a x² + p b y² + p c z² = 0 with p ∤ a and b y² + c z² anisotropic mod p.
    tern_p2      aniso (∀ y z, p ∣ b y² + c z² ⇒ p ∣ y ∧ p ∣ z), p ∤ a, a x² + p b y² + p c z² = 0  ⇒  p ∣ x, y, z
    tern_p2_no   with u x + v y + w z = 1: no point
    ex7t2        x² + 7y² + 7z² = 0 has no primitive point (LegAniso.ex7)
  Together with LegTern.tern_p this covers the odd-prime local obstructions of a diagonal ternary form whose
  coefficients have p-valuation ≤ 1 (after scaling the form so that at most two coefficients are divisible by p).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegTern

namespace LibLegTern2
open LibGcd LibNormPiA LibLocalTern LibLegAniso LibLegTern

/-- **p divides two coefficients.** -/
theorem tern_p2 {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 0 < p) {a b c : Int}
    (hA : ∀ y z : Int, IDv (p : Int) (b * (y * y) + c * (z * z)) → IDv (p : Int) y ∧ IDv (p : Int) z)
    (ha : ¬ IDv (p : Int) a) {x y z : Int}
    (e : a * (x * x) + (p : Int) * b * (y * y) + (p : Int) * c * (z * z) = 0) :
    IDv (p : Int) x ∧ IDv (p : Int) y ∧ IDv (p : Int) z := by
  have h1 : IDv (p : Int) (a * (x * x)) := ⟨-(b * (y * y) + c * (z * z)), by
    have e2 : a * (x * x) = (a * (x * x) + (p : Int) * b * (y * y) + (p : Int) * c * (z * z))
        - (p : Int) * (b * (y * y) + c * (z * z)) := by lib_int
    rw [e2, e]; lib_int⟩
  have hx : IDv (p : Int) x := by
    cases euclid_int hP h1 with
    | inl h => exact absurd h ha
    | inr h =>
      cases euclid_int hP h with
      | inl h' => exact h'
      | inr h' => exact h'
  obtain ⟨x1, hx1⟩ := hx
  have e3 : (p : Int) * ((p : Int) * (a * (x1 * x1)) + (b * (y * y) + c * (z * z))) = 0 := by
    rw [← e, hx1]; lib_int
  have e4 := int_cancel hp e3
  have h2 : IDv (p : Int) (b * (y * y) + c * (z * z)) := ⟨-(a * (x1 * x1)), by
    have e5 : b * (y * y) + c * (z * z)
        = ((p : Int) * (a * (x1 * x1)) + (b * (y * y) + c * (z * z))) - (p : Int) * (a * (x1 * x1)) := by lib_int
    rw [e5, e4]; lib_int⟩
  obtain ⟨hy, hz⟩ := hA y z h2
  exact ⟨⟨x1, hx1⟩, hy, hz⟩

/-- **No primitive point.** -/
theorem tern_p2_no {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {a b c : Int}
    (hA : ∀ y z : Int, IDv (p : Int) (b * (y * y) + c * (z * z)) → IDv (p : Int) y ∧ IDv (p : Int) z)
    (ha : ¬ IDv (p : Int) a) {x y z u v w : Int} (huvw : u * x + v * y + w * z = 1)
    (e : a * (x * x) + (p : Int) * b * (y * y) + (p : Int) * c * (z * z) = 0) : False := by
  obtain ⟨⟨x1, hx⟩, ⟨y1, hy⟩, ⟨z1, hz⟩⟩ := tern_p2 hP (Nat.lt_of_lt_of_le (by decide) hp2) hA ha e
  have e1 : (1 : Int) = (p : Int) * (u * x1 + v * y1 + w * z1) := by rw [← huvw, hx, hy, hz]; lib_int
  exact prim_contra hp2 (S := (p : Int)) (R := 0) (u := u * x1 + v * y1 + w * z1) (v := 0)
    (by rw [e1]; lib_int) ⟨1, by lib_int⟩ ⟨0, by lib_int⟩

/-- x² + 7y² + 7z² = 0 has no primitive point -/
theorem ex7t2 {x y z u v w : Int} (huvw : u * x + v * y + w * z = 1)
    (e : 1 * (x * x) + ((7 : Nat) : Int) * 1 * (y * y) + ((7 : Nat) : Int) * 1 * (z * z) = 0) : False :=
  tern_p2_no (p := 7) (LibPrimeTest.isPrimeB_sound (by decide)) (by decide) (a := 1) (b := 1) (c := 1)
    (fun _ _ h => ex7 h) (not_dvd_one (by decide)) huvw e

end LibLegTern2

#print axioms LibLegTern2.tern_p2
#print axioms LibLegTern2.tern_p2_no
#print axioms LibLegTern2.ex7t2
