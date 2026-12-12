/-
  lang/HeckeU3 — T51 / G4 (b2), (E1b uniform) step (U3), the algebra: **two Brandt rows give the Hecke relation**.
  If for a prime p the two theta series satisfy
    r₁(pn) + p r₁(n/p) = x r₁(n) + (p + 1 − x) r_A(n),
    r_A(pn) + p r_A(n/p) = y r₁(n) + (p + 1 − y) r_A(n),
  and r₁ − r_A = 4a at pn, n/p and n, then a(pn) + p a(n/p) = (x − y) a(n).
  (B(2) is x = 1, y = 3: Iso11T2z.comb; this is the form used for every p.)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace HeckeU3

/-- 4 u = 4 v ⇒ u = v. -/
theorem four_cancel (u v : Int) (h : 4 * u = 4 * v) : u = v := by
  have z : 4 * (u - v) = 0 := by
    calc 4 * (u - v) = 4 * u - 4 * v := by lib_int
      _ = 4 * v - 4 * v := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ z with
  | inl h4 => exact absurd h4 (fun e => Nat.noConfusion (Int.ofNat.inj e))
  | inr h0 =>
    calc u = (u - v) + v := by lib_int
      _ = 0 + v := by rw [h0]; rfl
      _ = v := by lib_int

/-- **the Hecke relation from the two rows.** -/
theorem hecke (p x y : Int) (s1pn s1q s1n sApn sAq sAn apn aq an : Int)
    (row1 : s1pn + p * s1q = x * s1n + (p + 1 - x) * sAn)
    (row2 : sApn + p * sAq = y * s1n + (p + 1 - y) * sAn)
    (e1 : s1pn - sApn = 4 * apn) (e2 : s1q - sAq = 4 * aq) (e3 : s1n - sAn = 4 * an) :
    apn + p * aq = (x - y) * an := by
  apply four_cancel
  calc 4 * (apn + p * aq) = (s1pn - sApn) + p * (s1q - sAq) := by rw [e1, e2]; lib_int
    _ = (s1pn + p * s1q) - (sApn + p * sAq) := by lib_int
    _ = (x * s1n + (p + 1 - x) * sAn) - (y * s1n + (p + 1 - y) * sAn) := by rw [row1, row2]
    _ = (x - y) * (s1n - sAn) := by lib_int
    _ = (x - y) * (4 * an) := by rw [e3]
    _ = 4 * ((x - y) * an) := by lib_int

end HeckeU3

#print axioms HeckeU3.four_cancel
#print axioms HeckeU3.hecke
