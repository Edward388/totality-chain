/-
  hodge/Pairs4m.lean — T41 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 73: every
  balanced length-4 character of the degree-73 Fermat surface is a union of two complementary pairs. The single rfl
  ran out of memory at 64G, so the check is split by the first entry (Pairs4Split.badQ_split) into the pieces
  hodge/Pairs4mS1 … S7, each rfl.

  Lean 4 core plus hodge/Pairs4Split, hodge/Pairs4mS1–S7.
-/
import hodge.Pairs4Split
import hodge.Pairs4mS1
import hodge.Pairs4mS2
import hodge.Pairs4mS3
import hodge.Pairs4mS4
import hodge.Pairs4mS5
import hodge.Pairs4mS6
import hodge.Pairs4mS7

namespace Pairs4m

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r73 : Pairs4.badQ 73 = [] := by
  rw [Pairs4Split.badQ_split]
  show Pairs4Split.badQAt 73 1 ++ (Pairs4Split.badQAt 73 2 ++ (Pairs4Split.badQAt 73 3 ++ (Pairs4Split.badQAt 73 4 ++ (Pairs4Split.badQAt 73 5 ++ (Pairs4Split.badQAt 73 6 ++ (Pairs4Split.badQAt 73 7 ++ (Pairs4Split.badQAt 73 8 ++ (Pairs4Split.badQAt 73 9 ++ (Pairs4Split.badQAt 73 10 ++ (Pairs4Split.badQAt 73 11 ++ (Pairs4Split.badQAt 73 12 ++ (Pairs4Split.badQAt 73 13 ++ (Pairs4Split.badQAt 73 14 ++ (Pairs4Split.badQAt 73 15 ++ (Pairs4Split.badQAt 73 16 ++ (Pairs4Split.badQAt 73 17 ++ (Pairs4Split.badQAt 73 18 ++ (Pairs4Split.badQAt 73 19 ++ (Pairs4Split.badQAt 73 20 ++ (Pairs4Split.badQAt 73 21 ++ (Pairs4Split.badQAt 73 22 ++ (Pairs4Split.badQAt 73 23 ++ (Pairs4Split.badQAt 73 24 ++ (Pairs4Split.badQAt 73 25 ++ (Pairs4Split.badQAt 73 26 ++ (Pairs4Split.badQAt 73 27 ++ (Pairs4Split.badQAt 73 28 ++ (Pairs4Split.badQAt 73 29 ++ (Pairs4Split.badQAt 73 30 ++ (Pairs4Split.badQAt 73 31 ++ (Pairs4Split.badQAt 73 32 ++ (Pairs4Split.badQAt 73 33 ++ (Pairs4Split.badQAt 73 34 ++ (Pairs4Split.badQAt 73 35 ++ (Pairs4Split.badQAt 73 36 ++ (Pairs4Split.badQAt 73 37 ++ (Pairs4Split.badQAt 73 38 ++ (Pairs4Split.badQAt 73 39 ++ (Pairs4Split.badQAt 73 40 ++ (Pairs4Split.badQAt 73 41 ++ (Pairs4Split.badQAt 73 42 ++ (Pairs4Split.badQAt 73 43 ++ (Pairs4Split.badQAt 73 44 ++ (Pairs4Split.badQAt 73 45 ++ (Pairs4Split.badQAt 73 46 ++ (Pairs4Split.badQAt 73 47 ++ (Pairs4Split.badQAt 73 48 ++ (Pairs4Split.badQAt 73 49 ++ (Pairs4Split.badQAt 73 50 ++ (Pairs4Split.badQAt 73 51 ++ (Pairs4Split.badQAt 73 52 ++ (Pairs4Split.badQAt 73 53 ++ (Pairs4Split.badQAt 73 54 ++ (Pairs4Split.badQAt 73 55 ++ (Pairs4Split.badQAt 73 56 ++ (Pairs4Split.badQAt 73 57 ++ (Pairs4Split.badQAt 73 58 ++ (Pairs4Split.badQAt 73 59 ++ (Pairs4Split.badQAt 73 60 ++ (Pairs4Split.badQAt 73 61 ++ (Pairs4Split.badQAt 73 62 ++ (Pairs4Split.badQAt 73 63 ++ (Pairs4Split.badQAt 73 64 ++ (Pairs4Split.badQAt 73 65 ++ (Pairs4Split.badQAt 73 66 ++ (Pairs4Split.badQAt 73 67 ++ (Pairs4Split.badQAt 73 68 ++ (Pairs4Split.badQAt 73 69 ++ (Pairs4Split.badQAt 73 70 ++ (Pairs4Split.badQAt 73 71 ++ (Pairs4Split.badQAt 73 72 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = []
  rw [Pairs4mS1.x1, Pairs4mS1.x2, Pairs4mS1.x3, Pairs4mS1.x4, Pairs4mS1.x5, Pairs4mS1.x6, Pairs4mS1.x7, Pairs4mS1.x8, Pairs4mS1.x9, Pairs4mS1.x10, Pairs4mS1.x11, Pairs4mS2.x12, Pairs4mS2.x13, Pairs4mS2.x14, Pairs4mS2.x15, Pairs4mS2.x16, Pairs4mS2.x17, Pairs4mS2.x18, Pairs4mS2.x19, Pairs4mS2.x20, Pairs4mS2.x21, Pairs4mS2.x22, Pairs4mS3.x23, Pairs4mS3.x24, Pairs4mS3.x25, Pairs4mS3.x26, Pairs4mS3.x27, Pairs4mS3.x28, Pairs4mS3.x29, Pairs4mS3.x30, Pairs4mS3.x31, Pairs4mS3.x32, Pairs4mS3.x33, Pairs4mS4.x34, Pairs4mS4.x35, Pairs4mS4.x36, Pairs4mS4.x37, Pairs4mS4.x38, Pairs4mS4.x39, Pairs4mS4.x40, Pairs4mS4.x41, Pairs4mS4.x42, Pairs4mS4.x43, Pairs4mS4.x44, Pairs4mS5.x45, Pairs4mS5.x46, Pairs4mS5.x47, Pairs4mS5.x48, Pairs4mS5.x49, Pairs4mS5.x50, Pairs4mS5.x51, Pairs4mS5.x52, Pairs4mS5.x53, Pairs4mS5.x54, Pairs4mS5.x55, Pairs4mS6.x56, Pairs4mS6.x57, Pairs4mS6.x58, Pairs4mS6.x59, Pairs4mS6.x60, Pairs4mS6.x61, Pairs4mS6.x62, Pairs4mS6.x63, Pairs4mS6.x64, Pairs4mS6.x65, Pairs4mS6.x66, Pairs4mS7.x67, Pairs4mS7.x68, Pairs4mS7.x69, Pairs4mS7.x70, Pairs4mS7.x71, Pairs4mS7.x72]
  rfl

end Pairs4m

#print axioms Pairs4m.r73
