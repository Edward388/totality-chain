/-
  lang/DedEx7 — Dedekind's test of lang/DedTest on the example of the K7c obstruction (LGL P2d-0, T4, Tr23f-3g,
  K7c, MG8-e6). At ℓ = 7 (j = 5):
    θ = ζ_7 + ζ_7^(−1), G = x³ + x² − 2x − 1 ≡ (x − 2)³ (mod 7), G = (x − 2)³ + 7 (x − 1)², and (x − 1)² at x = 2
      is 1 ≢ 0: the test passes, ℤ_7[θ] is integrally closed at 7                                    (ex_theta)
    θ′ = 7θ, G′ = x³ + 7x² − 98x − 343 ≡ x³, G′ = x³ + 7 (x² − 14x − 49), and x² − 14x − 49 at x = 0 is −49 ≡ 0:
      the test fails (ℤ_7[θ′] is not integrally closed: σθ′ = θ′²/7 − 14)                            (ex_seven_theta)
  Concrete computations by rfl.
    ex_theta, ex_seven_theta
  Lean 4 core plus lang/DedTest; no axioms.
-/
import lang.DedTest

namespace DedEx7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **θ = ζ_7 + ζ_7^(−1) passes Dedekind's test at 7.** -/
theorem ex_theta : DedTest.dedT 5 (-1) [-2, 1] [-2] 2 [1, -2, 1] = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **7θ fails it.** -/
theorem ex_seven_theta : DedTest.dedT 5 (-343) [-98, 7] [0] 2 [-49, -14, 1] = false := rfl

end DedEx7

#print axioms DedEx7.ex_theta
#print axioms DedEx7.ex_seven_theta
