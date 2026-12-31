/-
  lib/QR5Conv.lean — T46 shared library, cycle 201: converse of QR5 — q ≡ ±1 (mod 5) ⇒ 5 is a square mod q.

    five_square_of_mod   q = 2g + 1 prime, g ≠ 2, rem 5 q = 1 ∨ 4 ⇒ ∃ y, rem q (y y) = rem q 5
    five_square_iff      equivalence combining both directions
  Lean 4 core only, no axioms.
-/
import lib.QR5

namespace LibQR5Conv
open LibMod LibFTAB LibQR5

theorem five_square_of_mod (g : Nat) (hq : FTAChain.Pr (g + g + 1)) (hne : 2 ≠ g)
    (hm : FTAChain.rem 5 (g + g + 1) = 1 ∨ FTAChain.rem 5 (g + g + 1) = 4) :
    ∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (2 + 2 + 1) := by
  have hp : FTAChain.Pr (2 + 2 + 1) := pr_of_isPrimeB (by decide)
  have hpar : QRChain.par (2 * g) = false := by rw [show 2 * g = g + g by lib_nat]; exact par_double g
  have key := (QRChain.qr_law_iff 2 g hp hq hne).2 hpar
  apply key.1
  rcases hm with h1 | h4
  · refine ⟨1, ?_⟩
    show FTAChain.rem 5 (1 * 1) = FTAChain.rem 5 (g + g + 1)
    rw [h1, show (5 : Nat) = 4 + 1 from rfl, rem_eq_qr]; decide
  · refine ⟨2, ?_⟩
    show FTAChain.rem 5 (2 * 2) = FTAChain.rem 5 (g + g + 1)
    rw [h4, show (5 : Nat) = 4 + 1 from rfl, rem_eq_qr]; decide

theorem five_square_iff (g : Nat) (hq : FTAChain.Pr (g + g + 1)) (hne : 2 ≠ g) :
    (∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (2 + 2 + 1)) ↔
      (FTAChain.rem 5 (g + g + 1) = 1 ∨ FTAChain.rem 5 (g + g + 1) = 4) :=
  ⟨five_square_mod g hq hne, five_square_of_mod g hq hne⟩

end LibQR5Conv

#print axioms LibQR5Conv.five_square_iff

#print axioms LibQR5Conv.five_square_of_mod
