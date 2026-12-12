/-
  lang/CRT — T51 / G4 (b1) at all n, tool for (sw1b): **the Chinese remainder theorem over ℤ** for m, n with a Bezout
  relation a m + b n = 1:
    exists_    x = r b n + s a m satisfies x ≡ r (mod m) and x ≡ s (mod n);
    unique     m | d and n | d ⇒ m n | d.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace CRT

/-- **existence**: x − r = m (s a − r a) … explicitly, x = r + m (s a − r a) and x = s + n (r b − s b). -/
theorem exists_ (m n a b r s : Int) (hab : a * m + b * n = 1) :
    r * b * n + s * a * m = r + m * (s * a - r * a) ∧ r * b * n + s * a * m = s + n * (r * b - s * b) := by
  have hb : b * n = 1 - a * m := by rw [← hab]; lib_int
  have ha : a * m = 1 - b * n := by rw [← hab]; lib_int
  constructor
  · calc r * b * n + s * a * m = r * (b * n) + s * a * m := by lib_int
      _ = r * (1 - a * m) + s * a * m := by rw [hb]
      _ = r + m * (s * a - r * a) := by lib_int
  · calc r * b * n + s * a * m = r * b * n + s * (a * m) := by lib_int
      _ = r * b * n + s * (1 - b * n) := by rw [ha]
      _ = s + n * (r * b - s * b) := by lib_int

/-- **uniqueness**: m | d, n | d ⇒ m n | d. -/
theorem unique (m n a b d k l : Int) (hab : a * m + b * n = 1) (hk : d = m * k) (hl : d = n * l) :
    d = m * n * (a * l + b * k) :=
  calc d = d * (a * m + b * n) := by rw [hab]; lib_int
    _ = a * m * d + b * n * d := by lib_int
    _ = a * m * (n * l) + b * n * (m * k) := by rw [← hl, ← hk]
    _ = m * n * (a * l + b * k) := by lib_int

end CRT

#print axioms CRT.exists_
#print axioms CRT.unique
