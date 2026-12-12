/-
  lib/FTABridge.lean — T46 shared library, cycle 197: fast FTAChain.rem and FTAChain.Pr (agent1 "QRChain.qr_law_iff — blocked on rem evaluation").

    rem_eq_md        FTAChain.rem (m+1) n = LibMod.md (m+1) n
    rem_eq_qr        = (LibVal.qr (m+1) n).2        — verified remainder, fast in the kernel (rw then decide)
    pr_of_isPrimeB   LibPrimeTest.isPrimeB p = true ⇒ FTAChain.Pr p   (decide instead of trial division for large cases)
    tests: FTAChain.rem 5 123456789 = 4,  FTAChain.Pr 5,  FTAChain.Pr 1000003
  Lean 4 core only, no axioms.
-/
import lib.PrimeTest
import FTAChain
import lib.Pratt
import lib.NatSub

namespace LibFTAB
open LibMod

theorem rem_eq_md (m n : Nat) : FTAChain.rem (m + 1) n = md (m + 1) n := by
  obtain ⟨q, r, k, hn, hr, hrem⟩ := FTAChain.rem_spec m n
  rw [hrem]
  have hlt : r < m + 1 := by rw [← hr]; show r + 1 ≤ r + (k + 1); lib_nat_le
  exact ((md_unique hlt (q := q) (by rw [hn]; lib_nat)).1).symm

theorem rem_eq_qr (m n : Nat) : FTAChain.rem (m + 1) n = (LibVal.qr (m + 1) n).2 := by
  rw [rem_eq_md, (LibVal.qr_spec (Nat.succ_le_succ (Nat.zero_le m)) n).2]

theorem pr_of_isPrimeB {p : Nat} (h : LibPrimeTest.isPrimeB p = true) : FTAChain.Pr p := by
  have h2 := LibPrattC.two_le_of_isPrimeB h
  obtain ⟨j, hj⟩ := LibNatSub.le_ex h2
  refine ⟨⟨j, by rw [hj]; lib_nat⟩, fun d ⟨q, hq⟩ => LibPrimeTest.isPrimeB_sound h d ⟨q, by rw [hq]; lib_nat⟩⟩

example : FTAChain.rem 5 123456789 = 4 := by rw [show (5 : Nat) = 4 + 1 from rfl, rem_eq_qr]; decide
example : FTAChain.Pr 5 := pr_of_isPrimeB (by decide)
set_option maxRecDepth 20000 in
example : FTAChain.Pr 1000003 := pr_of_isPrimeB (by decide)

end LibFTAB

#print axioms LibFTAB.rem_eq_md
#print axioms LibFTAB.rem_eq_qr
#print axioms LibFTAB.pr_of_isPrimeB
