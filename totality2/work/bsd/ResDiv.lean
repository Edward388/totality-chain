/-
  bsd/ResDiv.lean — T39 (goal G289e-3): common divisors of the two quadratic factors of the coverings C5, C7 of
  E_42486. Resultant identities (coefficients from tools/g289e_res.py):
    c5_res_x   (3X − 4Z)·G1 + (16X + 3Z)·G2 = 73·X³,      c5_res_z   (−4X − 3Z)·G1 + (3X − 16Z)·G2 = 73·Z³,
    c7_res_x   (8X + 9Z)·H1 + (9X − 2Z)·H2 = 97·X³,       c7_res_z   (9X − 8Z)·H1 + (−2X − 9Z)·H2 = 97·Z³,
  with G1 = 3X² − 16XZ − 3Z², G2 = 4X² + 3XZ − 4Z², H1 = 2X² + 9XZ − 2Z², H2 = 9X² − 8XZ − 9Z²; and with
  uX + vZ = 1 (X, Z coprime), (uX + vZ)⁵ = 1 splits into multiples of X³ and Z³, so
    c5_gcd     d ∣ G1, d ∣ G2 ⇒ d ∣ 73,      c7_gcd     d ∣ H1, d ∣ H2 ⇒ d ∣ 97.
  Lean 4 core plus lib/Gcd (IDv, idv_lin), lib/IntRing (lib_int).
-/
import lib.Gcd

namespace ResDiv
open LibGcd LibInt

def G1 (X Z : Int) : Int := 3 * X * X - 16 * X * Z - 3 * Z * Z
def G2 (X Z : Int) : Int := 4 * X * X + 3 * X * Z - 4 * Z * Z
def H1 (X Z : Int) : Int := 2 * X * X + 9 * X * Z - 2 * Z * Z
def H2 (X Z : Int) : Int := 9 * X * X - 8 * X * Z - 9 * Z * Z

theorem c5_res_x (X Z : Int) : (3 * X - 4 * Z) * G1 X Z + (16 * X + 3 * Z) * G2 X Z = 73 * (X * X * X) := by
  show (3 * X - 4 * Z) * (3 * X * X - 16 * X * Z - 3 * Z * Z) + (16 * X + 3 * Z) * (4 * X * X + 3 * X * Z - 4 * Z * Z)
    = 73 * (X * X * X)
  lib_int
theorem c5_res_z (X Z : Int) : (-4 * X - 3 * Z) * G1 X Z + (3 * X - 16 * Z) * G2 X Z = 73 * (Z * Z * Z) := by
  show (-4 * X - 3 * Z) * (3 * X * X - 16 * X * Z - 3 * Z * Z) + (3 * X - 16 * Z) * (4 * X * X + 3 * X * Z - 4 * Z * Z)
    = 73 * (Z * Z * Z)
  lib_int
theorem c7_res_x (X Z : Int) : (8 * X + 9 * Z) * H1 X Z + (9 * X - 2 * Z) * H2 X Z = 97 * (X * X * X) := by
  show (8 * X + 9 * Z) * (2 * X * X + 9 * X * Z - 2 * Z * Z) + (9 * X - 2 * Z) * (9 * X * X - 8 * X * Z - 9 * Z * Z)
    = 97 * (X * X * X)
  lib_int
theorem c7_res_z (X Z : Int) : (9 * X - 8 * Z) * H1 X Z + (-2 * X - 9 * Z) * H2 X Z = 97 * (Z * Z * Z) := by
  show (9 * X - 8 * Z) * (2 * X * X + 9 * X * Z - 2 * Z * Z) + (-2 * X - 9 * Z) * (9 * X * X - 8 * X * Z - 9 * Z * Z)
    = 97 * (Z * Z * Z)
  lib_int

/-- (uX + vZ)⁵ = X³·P + Z³·Q -/
theorem fifth (X Z u v : Int) :
    (u * X + v * Z) * (u * X + v * Z) * (u * X + v * Z) * (u * X + v * Z) * (u * X + v * Z)
      = (X * X * X) * (u * u * u * u * u * X * X + 5 * u * u * u * u * v * X * Z + 10 * u * u * u * v * v * Z * Z)
        + (Z * Z * Z) * (10 * u * u * v * v * v * X * X + 5 * u * v * v * v * v * X * Z + v * v * v * v * v * Z * Z) := by
  lib_int

/-- d ∣ R·X³, d ∣ R·Z³, uX + vZ = 1 ⇒ d ∣ R -/
theorem dvd_of_cubes (X Z u v d R : Int) (huv : u * X + v * Z = 1) (hx : IDv d (R * (X * X * X)))
    (hz : IDv d (R * (Z * Z * Z))) : IDv d R := by
  obtain ⟨c, hc⟩ := idv_lin hx hz (u * u * u * u * u * X * X + 5 * u * u * u * u * v * X * Z + 10 * u * u * u * v * v * Z * Z)
    (10 * u * u * v * v * v * X * X + 5 * u * v * v * v * v * X * Z + v * v * v * v * v * Z * Z)
  refine ⟨c, ?_⟩
  rw [← hc]
  have h5 := fifth X Z u v
  rw [huv] at h5
  calc R = R * (1 * 1 * 1 * 1 * 1) := by lib_int
    _ = R * ((X * X * X) * (u * u * u * u * u * X * X + 5 * u * u * u * u * v * X * Z + 10 * u * u * u * v * v * Z * Z)
        + (Z * Z * Z) * (10 * u * u * v * v * v * X * X + 5 * u * v * v * v * v * X * Z + v * v * v * v * v * Z * Z)) := by
          rw [h5]
    _ = _ := by lib_int

/-- **C5: a common divisor of G1(X, Z), G2(X, Z) with X, Z coprime divides 73** -/
theorem c5_gcd (X Z u v d : Int) (huv : u * X + v * Z = 1) (h1 : IDv d (G1 X Z)) (h2 : IDv d (G2 X Z)) :
    IDv d 73 := by
  have hx := idv_lin h1 h2 (3 * X - 4 * Z) (16 * X + 3 * Z)
  have hz := idv_lin h1 h2 (-4 * X - 3 * Z) (3 * X - 16 * Z)
  rw [c5_res_x] at hx
  rw [c5_res_z] at hz
  exact dvd_of_cubes X Z u v d 73 huv hx hz

/-- **C7: a common divisor of H1(X, Z), H2(X, Z) with X, Z coprime divides 97** -/
theorem c7_gcd (X Z u v d : Int) (huv : u * X + v * Z = 1) (h1 : IDv d (H1 X Z)) (h2 : IDv d (H2 X Z)) :
    IDv d 97 := by
  have hx := idv_lin h1 h2 (8 * X + 9 * Z) (9 * X - 2 * Z)
  have hz := idv_lin h1 h2 (9 * X - 8 * Z) (-2 * X - 9 * Z)
  rw [c7_res_x] at hx
  rw [c7_res_z] at hz
  exact dvd_of_cubes X Z u v d 97 huv hx hz

end ResDiv

#print axioms ResDiv.c5_res_x
#print axioms ResDiv.c5_res_z
#print axioms ResDiv.c7_res_x
#print axioms ResDiv.c7_res_z
#print axioms ResDiv.fifth
#print axioms ResDiv.dvd_of_cubes
#print axioms ResDiv.c5_gcd
#print axioms ResDiv.c7_gcd
