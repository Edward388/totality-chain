/-
  lib/acc/AccSymLChk.lean — T46 shared library, P vs NP cell 5' (round 1247, finite part of the symmetric-large-gate case).
  chk11: for every nondecreasing choice of eleven steps in Z/6, some value mod 6 is reached by two subsets whose sizes
  differ by 6 mod 12 (anyJ); chk10: ten need not. Used with large gates that depend only on the count of ones mod 6:
  sizes differing by 6 flip the second count bit while those gates do not change.
  Lean 4 core only, kernel decision, no axioms.
-/
import lib.acc.AccFull1Chk
namespace LibAccSymLChk
open LibAccIndep6Chk (meet)
open LibAccFull1Chk (S12 step allD st0)

/-- Some value mod 6 is reached by two counts that differ by 6 (mod 12). -/
def anyJ (s : S12) : Bool :=
  meet s.b0 s.b6 || meet s.b1 s.b7 || meet s.b2 s.b8 || meet s.b3 s.b9 || meet s.b4 s.b10 || meet s.b5 s.b11

/-- Nondecreasing step choices from lo; every leaf has anyJ. -/
def allJ : Nat → Nat → S12 → Bool
  | 0, _, s => anyJ s
  | n + 1, lo, s => allD (allJ n) s lo (6 - lo)

/-- **chk11.** Eleven steps: some value mod 6 is reached by two subsets whose sizes differ by 6 (mod 12). -/
theorem chk11 : allJ 11 0 st0 = true := by decide +kernel

/-- Ten steps need not (11 is sharp for this test). -/
theorem chk10 : allJ 10 0 st0 = false := by decide +kernel

end LibAccSymLChk

#print axioms LibAccSymLChk.chk11
#print axioms LibAccSymLChk.chk10
