/-
  bsd/DenCurve.lean — T39 goal G906a4-3d2b (integer model): a rational point (p/q, r/s) of y² = x³ − n²x written in
  lowest terms (a·q + b·p = 1, c·s + e·r = 1, q, s > 0) satisfies s² = q³, hence (bsd/DenSq.cube_sq) q = d², s = d³:
  every rational point is (u/d², v/d³) with gcd(u, d) = 1.
    cop_cube    a·x + b·y = 1  ⇒  b³·y³ + (…)·x = 1
    cop_shift   a·x + b·y = 1  ⇒  a·(x − t·y) + (b + a·t)·y = 1
    cop_swap    a·x + b·y = 1  ⇒  b·y + a·x = 1
    den_eq      r²·q³ = s²·(p³ − n²·p·q²), coprime  ⇒  s² = q³
    den_sq      … ⇒ ∃ d, q = d², s = d³
  Lean 4 core plus bsd/TorInt, bsd/DescInt, bsd/DenSq.
-/
import bsd.TorInt
import bsd.DescInt
import bsd.DenSq

namespace DenCurve
open LibGcd GcdDbl

theorem cop_cube (x y a b : Int) (h : a * x + b * y = 1) :
    (b * b * b) * (y * y * y) + (a * (a * x * (a * x) + a * x * (b * y) + a * x * (b * y) + a * x * (b * y)
      + b * y * (b * y) + b * y * (b * y) + b * y * (b * y))) * x = 1 := by
  have e : (b * b * b) * (y * y * y) + (a * (a * x * (a * x) + a * x * (b * y) + a * x * (b * y) + a * x * (b * y)
      + b * y * (b * y) + b * y * (b * y) + b * y * (b * y))) * x
      = (a * x + b * y) * (a * x + b * y) * (a * x + b * y) := by lib_int
  rw [e, h]
  all_goals lib_int

theorem cop_shift (x y a b t : Int) (h : a * x + b * y = 1) : a * (x - t * y) + (b + a * t) * y = 1 := by
  have e : a * (x - t * y) + (b + a * t) * y = a * x + b * y := by lib_int
  rw [e, h]

theorem cop_swap (x y a b : Int) (h : a * x + b * y = 1) : b * y + a * x = 1 := by
  have e : b * y + a * x = a * x + b * y := by lib_int
  rw [e, h]

/-- **Denominators of a rational point**: s² = q³. -/
theorem den_eq (q s : Nat) (hq : 0 < q) (hs : 0 < s) (p r n a b c e : Int)
    (hpq : a * Int.ofNat q + b * p = 1) (hrs : c * Int.ofNat s + e * r = 1)
    (heq : r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      = Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q)) :
    s * s = q * q * q := by
  -- q³ ∣ s²
  have k1 := cop_cube _ _ _ _ hpq
  have k2 := cop_shift _ _ _ _ (n * n * p * Int.ofNat q) k1
  have k3 := cop_cube _ _ _ _ k2
  have d1 : IDv (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      ((p * p * p - n * n * p * Int.ofNat q * Int.ofNat q) * (Int.ofNat s * Int.ofNat s)) :=
    ⟨r * r, by rw [show (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q) * (Int.ofNat s * Int.ofNat s)
        = Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q) by lib_int, ← heq]; lib_int⟩
  have g1 := TorInt.gauss_l _ _ _ _ _ k3 d1
  -- s² ∣ q³
  have m1 := TorInt.cop_sq _ _ _ _ hrs
  have m2 := TorInt.cop_sq _ _ _ _ (cop_swap _ _ _ _ m1)
  have d2 : IDv (Int.ofNat s * Int.ofNat s) (r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)) :=
    ⟨p * p * p - n * n * p * Int.ofNat q * Int.ofNat q, heq⟩
  have g2 := TorInt.gauss_l _ _ _ _ _ (cop_swap _ _ _ _ m2) d2
  have n1 : q * q * q ∣ s * s := idv_nat g1
  have n2 : s * s ∣ q * q * q := idv_nat g2
  have ps : 0 < s * s := Nat.mul_le_mul hs hs
  have pq : 0 < q * q * q := Nat.mul_le_mul (Nat.mul_le_mul hq hq) hq
  exact Nat.le_antisymm (DescInt.nat_dvd_le n2 pq) (DescInt.nat_dvd_le n1 ps)

/-- **Integer model**: q = d², s = d³. -/
theorem den_sq (q s : Nat) (hq : 0 < q) (hs : 0 < s) (p r n a b c e : Int)
    (hpq : a * Int.ofNat q + b * p = 1) (hrs : c * Int.ofNat s + e * r = 1)
    (heq : r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      = Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q)) :
    ∃ d, q = d * d ∧ s = d * d * d :=
  DenSq.cube_sq q s (den_eq q s hq hs p r n a b c e hpq hrs heq)

end DenCurve

#print axioms DenCurve.cop_cube
#print axioms DenCurve.cop_shift
#print axioms DenCurve.cop_swap
#print axioms DenCurve.den_eq
#print axioms DenCurve.den_sq
