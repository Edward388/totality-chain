/-
  hodge/Pairs4l.lean — T41 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 71: every
  balanced length-4 character of the degree-71 Fermat surface is a union of two complementary pairs. The single rfl
  ran out of memory at 64G, so the check is split by the first entry (Pairs4Split.badQ_split) into the pieces
  hodge/Pairs4lS1 … S7, each rfl.

  Lean 4 core plus hodge/Pairs4Split, hodge/Pairs4lS1–S7.
-/
import hodge.Pairs4Split
import hodge.Pairs4lS1
import hodge.Pairs4lS2
import hodge.Pairs4lS3
import hodge.Pairs4lS4
import hodge.Pairs4lS5
import hodge.Pairs4lS6
import hodge.Pairs4lS7

namespace Pairs4l

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r71 : Pairs4.badQ 71 = [] := by
  rw [Pairs4Split.badQ_split]
  show Pairs4Split.badQAt 71 1 ++ (Pairs4Split.badQAt 71 2 ++ (Pairs4Split.badQAt 71 3 ++ (Pairs4Split.badQAt 71 4 ++ (Pairs4Split.badQAt 71 5 ++ (Pairs4Split.badQAt 71 6 ++ (Pairs4Split.badQAt 71 7 ++ (Pairs4Split.badQAt 71 8 ++ (Pairs4Split.badQAt 71 9 ++ (Pairs4Split.badQAt 71 10 ++ (Pairs4Split.badQAt 71 11 ++ (Pairs4Split.badQAt 71 12 ++ (Pairs4Split.badQAt 71 13 ++ (Pairs4Split.badQAt 71 14 ++ (Pairs4Split.badQAt 71 15 ++ (Pairs4Split.badQAt 71 16 ++ (Pairs4Split.badQAt 71 17 ++ (Pairs4Split.badQAt 71 18 ++ (Pairs4Split.badQAt 71 19 ++ (Pairs4Split.badQAt 71 20 ++ (Pairs4Split.badQAt 71 21 ++ (Pairs4Split.badQAt 71 22 ++ (Pairs4Split.badQAt 71 23 ++ (Pairs4Split.badQAt 71 24 ++ (Pairs4Split.badQAt 71 25 ++ (Pairs4Split.badQAt 71 26 ++ (Pairs4Split.badQAt 71 27 ++ (Pairs4Split.badQAt 71 28 ++ (Pairs4Split.badQAt 71 29 ++ (Pairs4Split.badQAt 71 30 ++ (Pairs4Split.badQAt 71 31 ++ (Pairs4Split.badQAt 71 32 ++ (Pairs4Split.badQAt 71 33 ++ (Pairs4Split.badQAt 71 34 ++ (Pairs4Split.badQAt 71 35 ++ (Pairs4Split.badQAt 71 36 ++ (Pairs4Split.badQAt 71 37 ++ (Pairs4Split.badQAt 71 38 ++ (Pairs4Split.badQAt 71 39 ++ (Pairs4Split.badQAt 71 40 ++ (Pairs4Split.badQAt 71 41 ++ (Pairs4Split.badQAt 71 42 ++ (Pairs4Split.badQAt 71 43 ++ (Pairs4Split.badQAt 71 44 ++ (Pairs4Split.badQAt 71 45 ++ (Pairs4Split.badQAt 71 46 ++ (Pairs4Split.badQAt 71 47 ++ (Pairs4Split.badQAt 71 48 ++ (Pairs4Split.badQAt 71 49 ++ (Pairs4Split.badQAt 71 50 ++ (Pairs4Split.badQAt 71 51 ++ (Pairs4Split.badQAt 71 52 ++ (Pairs4Split.badQAt 71 53 ++ (Pairs4Split.badQAt 71 54 ++ (Pairs4Split.badQAt 71 55 ++ (Pairs4Split.badQAt 71 56 ++ (Pairs4Split.badQAt 71 57 ++ (Pairs4Split.badQAt 71 58 ++ (Pairs4Split.badQAt 71 59 ++ (Pairs4Split.badQAt 71 60 ++ (Pairs4Split.badQAt 71 61 ++ (Pairs4Split.badQAt 71 62 ++ (Pairs4Split.badQAt 71 63 ++ (Pairs4Split.badQAt 71 64 ++ (Pairs4Split.badQAt 71 65 ++ (Pairs4Split.badQAt 71 66 ++ (Pairs4Split.badQAt 71 67 ++ (Pairs4Split.badQAt 71 68 ++ (Pairs4Split.badQAt 71 69 ++ (Pairs4Split.badQAt 71 70 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = []
  rw [Pairs4lS1.x1, Pairs4lS1.x2, Pairs4lS1.x3, Pairs4lS1.x4, Pairs4lS1.x5, Pairs4lS1.x6, Pairs4lS1.x7, Pairs4lS1.x8, Pairs4lS1.x9, Pairs4lS1.x10, Pairs4lS1.x11, Pairs4lS2.x12, Pairs4lS2.x13, Pairs4lS2.x14, Pairs4lS2.x15, Pairs4lS2.x16, Pairs4lS2.x17, Pairs4lS2.x18, Pairs4lS2.x19, Pairs4lS2.x20, Pairs4lS2.x21, Pairs4lS2.x22, Pairs4lS3.x23, Pairs4lS3.x24, Pairs4lS3.x25, Pairs4lS3.x26, Pairs4lS3.x27, Pairs4lS3.x28, Pairs4lS3.x29, Pairs4lS3.x30, Pairs4lS3.x31, Pairs4lS3.x32, Pairs4lS3.x33, Pairs4lS4.x34, Pairs4lS4.x35, Pairs4lS4.x36, Pairs4lS4.x37, Pairs4lS4.x38, Pairs4lS4.x39, Pairs4lS4.x40, Pairs4lS4.x41, Pairs4lS4.x42, Pairs4lS4.x43, Pairs4lS4.x44, Pairs4lS5.x45, Pairs4lS5.x46, Pairs4lS5.x47, Pairs4lS5.x48, Pairs4lS5.x49, Pairs4lS5.x50, Pairs4lS5.x51, Pairs4lS5.x52, Pairs4lS5.x53, Pairs4lS5.x54, Pairs4lS5.x55, Pairs4lS6.x56, Pairs4lS6.x57, Pairs4lS6.x58, Pairs4lS6.x59, Pairs4lS6.x60, Pairs4lS6.x61, Pairs4lS6.x62, Pairs4lS6.x63, Pairs4lS6.x64, Pairs4lS6.x65, Pairs4lS6.x66, Pairs4lS7.x67, Pairs4lS7.x68, Pairs4lS7.x69, Pairs4lS7.x70]
  rfl

end Pairs4l

#print axioms Pairs4l.r71
