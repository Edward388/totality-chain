/-
  lang/HenselStep — T51 / G4 (b1) at all n, tool for (sw1b (ii)): **one Hensel step for N(x, y) + 1 ≡ 0**, N = x² + x y + 3 y²,
  over ℤ with q = p r (r = p^(e−1)):
    step_x  if N(x, y) + 1 = q t and (2x + y) a′ = 1 + p s, then with u = −t a′:  N(x + q u, y) + 1 = (q p)(−t s + r u²);
    step_y  if N(x, y) + 1 = q t and (x + 6y) b′ = 1 + p s, then with v = −t b′:  N(x, y + q v) + 1 = (q p)(−t s + 3 r v²).
  So a solution mod p^e with an invertible gradient coordinate mod p lifts to a solution mod p^(e+1).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace HenselStep

theorem step_x (x y t a' s r p : Int) (hN : x * x + x * y + 3 * (y * y) + 1 = (p * r) * t)
    (ha : (2 * x + y) * a' = 1 + p * s) :
    (x + (p * r) * (-(t * a'))) * (x + (p * r) * (-(t * a'))) + (x + (p * r) * (-(t * a'))) * y + 3 * (y * y) + 1
      = ((p * r) * p) * (-(t * s) + r * ((-(t * a')) * (-(t * a')))) := by
  calc (x + (p * r) * (-(t * a'))) * (x + (p * r) * (-(t * a'))) + (x + (p * r) * (-(t * a'))) * y + 3 * (y * y) + 1
      = (x * x + x * y + 3 * (y * y) + 1) + ((p * r) * (-t)) * ((2 * x + y) * a') + (p * r) * (p * r) * ((t * a') * (t * a')) := by lib_int
    _ = (p * r) * t + ((p * r) * (-t)) * (1 + p * s) + (p * r) * (p * r) * ((t * a') * (t * a')) := by rw [hN, ha]
    _ = ((p * r) * p) * (-(t * s) + r * ((-(t * a')) * (-(t * a')))) := by lib_int

theorem step_y (x y t b' s r p : Int) (hN : x * x + x * y + 3 * (y * y) + 1 = (p * r) * t)
    (hb : (x + 6 * y) * b' = 1 + p * s) :
    x * x + x * (y + (p * r) * (-(t * b'))) + 3 * ((y + (p * r) * (-(t * b'))) * (y + (p * r) * (-(t * b')))) + 1
      = ((p * r) * p) * (-(t * s) + 3 * (r * ((-(t * b')) * (-(t * b'))))) := by
  calc x * x + x * (y + (p * r) * (-(t * b'))) + 3 * ((y + (p * r) * (-(t * b'))) * (y + (p * r) * (-(t * b')))) + 1
      = (x * x + x * y + 3 * (y * y) + 1) + ((p * r) * (-t)) * ((x + 6 * y) * b') + 3 * ((p * r) * (p * r) * ((t * b') * (t * b'))) := by lib_int
    _ = (p * r) * t + ((p * r) * (-t)) * (1 + p * s) + 3 * ((p * r) * (p * r) * ((t * b') * (t * b'))) := by rw [hN, hb]
    _ = ((p * r) * p) * (-(t * s) + 3 * (r * ((-(t * b')) * (-(t * b'))))) := by lib_int

end HenselStep

#print axioms HenselStep.step_x
#print axioms HenselStep.step_y
