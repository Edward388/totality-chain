/-
  bsd/CopNum.lean — T39 (goal G906a3-2): the numerator of the doubling slope is prime to the denominator.
  With DblInt.num_mod (u² + n²d⁴ = u² + d·(n²d³)): if u and d have no common divisor other than 1, neither have
  u² + d·k and d, for every k. Hence in x(2R) = ((u² + n²d⁴)/(2vd))² the factor d of the denominator does not cancel,
  and d divides the reduced denominator of x(2R).
    dvd_of_add'   g ∣ X + Y, g ∣ Y ⇒ g ∣ X
    cop_sq        g ∣ u·u, g ∣ d, (u, d) coprime ⇒ g = 1
    cop_num       (u, d) coprime ⇒ (u·u + d·k, d) coprime
  Lean 4 core plus lib/Gcd.
-/
import lib.Gcd

namespace CopNum
open LibGcd

theorem dvd_of_add' (k X Y : Nat) (h1 : k ∣ X + Y) (h2 : k ∣ Y) : k ∣ X := by
  have i1 := idv_of_nat h1
  have i2 := idv_of_nat h2
  have i3 := idv_lin i1 i2 1 (-1)
  have e : (1 : Int) * Int.ofNat (X + Y) + (-1) * Int.ofNat Y = Int.ofNat X := by
    show (1 : Int) * (Int.ofNat X + Int.ofNat Y) + (-1) * Int.ofNat Y = Int.ofNat X
    lib_int
  rw [e] at i3
  exact idv_nat i3

theorem cop_sq (u d g : Nat) (hc : ∀ e, e ∣ u → e ∣ d → e = 1) (h1 : g ∣ u * u) (h2 : g ∣ d) : g = 1 := by
  have hg : ∀ e, e ∣ g → e ∣ u → e = 1 := fun e eg eu => hc e eu (dvd_trans' eg h2)
  exact hc g (gauss hg h1) h2

theorem cop_num (u d k : Nat) (hc : ∀ e, e ∣ u → e ∣ d → e = 1) :
    ∀ g, g ∣ u * u + d * k → g ∣ d → g = 1 := by
  intro g h1 h2
  exact cop_sq u d g hc (dvd_of_add' g (u * u) (d * k) h1 (dvd_mul_right' h2 k)) h2

end CopNum

#print axioms CopNum.dvd_of_add'
#print axioms CopNum.cop_sq
#print axioms CopNum.cop_num
