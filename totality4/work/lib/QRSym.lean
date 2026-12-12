/-
  lib/QRSym.lean — T46 shared library, cycle 199: if p ≡ 1 (mod 4) then (p/q) = (q/p) — symmetric form of QRChain.qr_law_iff.

    sym_of_even     p = 4a + 1, q = 2g + 1 prime, p ≠ q ⇒ (p is a square mod q ↔ q is a square mod p)
    Test: p = 13 (Pr via FTABridge.pr_of_isPrimeB)
  Lean 4 core only, no axioms.
-/
import lib.QR5

namespace LibQRSym
open LibFTAB LibQR5

theorem sym_of_even (a g : Nat) (hp : FTAChain.Pr (a + a + (a + a) + 1)) (hq : FTAChain.Pr (g + g + 1)) (hne : a + a ≠ g) :
    (∃ x, FTAChain.rem (a + a + (a + a) + 1) (x * x) = FTAChain.rem (a + a + (a + a) + 1) (g + g + 1)) ↔
      (∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (a + a + (a + a) + 1)) := by
  have hpar : QRChain.par ((a + a) * g) = false := by
    rw [show (a + a) * g = a * g + a * g by lib_nat]; exact par_double _
  exact (QRChain.qr_law_iff (a + a) g hp hq hne).2 hpar

/-- Test: 13 = 4·3 + 1. -/
example (g : Nat) (hq : FTAChain.Pr (g + g + 1)) (hne : 6 ≠ g) :
    (∃ x, FTAChain.rem 13 (x * x) = FTAChain.rem 13 (g + g + 1)) ↔
      (∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) 13) :=
  sym_of_even 3 g (pr_of_isPrimeB (by decide)) hq hne

end LibQRSym

#print axioms LibQRSym.sym_of_even
