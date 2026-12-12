/-
  lang/SWCong — T51 / G4 (b1) at all n, the algebraic step: **from r_Λ − r_A = 4a and the Siegel–Weil identity
  3 r_Λ + 2 r_A = 12 σ′ follows a − σ′ = 5 (5 (a − σ′) + 2 r_A), hence a ≡ σ′ (mod 5)**, and the exact form
  12 (a − σ′) = −5 r_A.  (Iso11E1a–e give the first identity; the second is open, OPEN_LEMMAS sw1–sw4.)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace SWCong

/-- the exact form. -/
theorem exact_form (r1 rA a s : Int) (h1 : r1 - rA = 4 * a) (h2 : 3 * r1 + 2 * rA = 12 * s) :
    12 * (a - s) = -5 * rA := by
  have e1 : r1 = rA + 4 * a := by rw [← h1]; lib_int
  rw [e1] at h2
  calc 12 * (a - s) = (3 * (rA + 4 * a) + 2 * rA) - 12 * s - 5 * rA := by lib_int
    _ = 12 * s - 12 * s - 5 * rA := by rw [h2]
    _ = -5 * rA := by lib_int

/-- **a ≡ σ′ (mod 5).** -/
theorem cong (r1 rA a s : Int) (h1 : r1 - rA = 4 * a) (h2 : 3 * r1 + 2 * rA = 12 * s) :
    a - s = 5 * (5 * (a - s) + 2 * rA) := by
  have h := exact_form r1 rA a s h1 h2
  calc a - s = 25 * (a - s) - 2 * (12 * (a - s)) := by lib_int
    _ = 25 * (a - s) - 2 * (-5 * rA) := by rw [h]
    _ = 5 * (5 * (a - s) + 2 * rA) := by lib_int

end SWCong

#print axioms SWCong.exact_form
#print axioms SWCong.cong
