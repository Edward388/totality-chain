/-
  lang/Hensel11 — T51 / G4 (b1) at all n, tool for (sw1b (ii)): **the Taylor expansion of the conic N(x, y) + 1** used for
  Hensel lifting of solutions of N h ≡ −1 (mod p^e):
    N(x + q u, y + q v) + 1 = (N(x, y) + 1) + q ((2x + y) u + (x + 6y) v) + q² N(u, v),
  and the gradient (2x + y, x + 6y) determines 11 x and 11 y (grad_inv), so on a solution mod p (p ∤ 22) it is nonzero mod p
  (scale121: 121 (N + 1) = N(11x, 11y) + 121).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Hensel11

def N (x y : Int) : Int := x * x + x * y + 3 * (y * y)

/-- **Taylor expansion.** -/
theorem taylor (x y q u v : Int) :
    N (x + q * u) (y + q * v) + 1 = (N x y + 1) + q * ((2 * x + y) * u + (x + 6 * y) * v) + q * q * N u v := by
  unfold N; lib_int

/-- the gradient determines (x, y) up to the factor 11: 11 x = 6 (2x + y) − (x + 6y), 11 y = 2 (x + 6y) − (2x + y). -/
theorem grad_inv (x y : Int) : 11 * x = 6 * (2 * x + y) - (x + 6 * y) ∧ 11 * y = 2 * (x + 6 * y) - (2 * x + y) :=
  ⟨by lib_int, by lib_int⟩

set_option maxHeartbeats 0 in
/-- **a zero gradient mod p forces 11 x, 11 y ≡ 0, hence N(x, y) + 1 ≡ 1 after multiplying by 121**:
    121 (N(x, y) + 1) = N(11x, 11y) + 121. -/
theorem scale121 (x y : Int) : 121 * (N x y + 1) = N (11 * x) (11 * y) + 121 := by
  unfold N; lib_int

end Hensel11

#print axioms Hensel11.N
#print axioms Hensel11.taylor
#print axioms Hensel11.grad_inv
#print axioms Hensel11.scale121
