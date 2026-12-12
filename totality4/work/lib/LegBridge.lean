/-
  lib/LegBridge.lean — T46 shared library, cycle 204: QRChain.legB (slow rem) = fast sqB.

    legB_eq_sqB      QRChain.legB (m+1) a = sqB (m+1) ((LibVal.qr (m+1) a).2)     (Bool equality)
    Test: legB 1000003 2 by rw, then decide
  Lean 4 core only, no axioms.
-/
import lib.SqResB

namespace LibLegB
open LibFTAB LibSqResB

theorem legB_eq_sqB (m a : Nat) : QRChain.legB (m + 1) a = sqB (m + 1) ((LibVal.qr (m + 1) a).2) := by
  rw [← rem_eq_qr]
  have h1 := QRChain.legB_iff m a
  have h2 := sqB_iff m a
  cases hl : QRChain.legB (m + 1) a <;> cases hs : sqB (m + 1) (FTAChain.rem (m + 1) a)
  · rfl
  · rw [hl] at h1; exact absurd (h1.2 (h2.1 hs)) (fun e => Bool.noConfusion e)
  · rw [hs] at h2; exact absurd (h2.2 (h1.1 hl)) (fun e => Bool.noConfusion e)
  · rfl

example : QRChain.legB 13 10 = true := by rw [show (13 : Nat) = 12 + 1 from rfl, legB_eq_sqB]; decide
example : QRChain.legB 13 5 = false := by rw [show (13 : Nat) = 12 + 1 from rfl, legB_eq_sqB]; decide
set_option maxRecDepth 20000 in
example : QRChain.legB 1009 2 = true := by rw [show (1009 : Nat) = 1008 + 1 from rfl, legB_eq_sqB]; decide

end LibLegB

#print axioms LibLegB.legB_eq_sqB
