/-
  hodge/Pairs4k.lean — T41 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 67: every
  balanced length-4 character of the degree-67 Fermat surface is a union of two complementary pairs. The single rfl
  ran out of memory at 64G, so the check is split by the first entry (Pairs4Split.badQ_split) into the pieces
  hodge/Pairs4kS1 … S6, each rfl.

  Lean 4 core plus hodge/Pairs4Split, hodge/Pairs4kS1–S6.
-/
import hodge.Pairs4Split
import hodge.Pairs4kS1
import hodge.Pairs4kS2
import hodge.Pairs4kS3
import hodge.Pairs4kS4
import hodge.Pairs4kS5
import hodge.Pairs4kS6

namespace Pairs4k

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r67 : Pairs4.badQ 67 = [] := by
  rw [Pairs4Split.badQ_split]
  show Pairs4Split.badQAt 67 1 ++ (Pairs4Split.badQAt 67 2 ++ (Pairs4Split.badQAt 67 3 ++ (Pairs4Split.badQAt 67 4 ++ (Pairs4Split.badQAt 67 5 ++ (Pairs4Split.badQAt 67 6 ++ (Pairs4Split.badQAt 67 7 ++ (Pairs4Split.badQAt 67 8 ++ (Pairs4Split.badQAt 67 9 ++ (Pairs4Split.badQAt 67 10 ++ (Pairs4Split.badQAt 67 11 ++ (Pairs4Split.badQAt 67 12 ++ (Pairs4Split.badQAt 67 13 ++ (Pairs4Split.badQAt 67 14 ++ (Pairs4Split.badQAt 67 15 ++ (Pairs4Split.badQAt 67 16 ++ (Pairs4Split.badQAt 67 17 ++ (Pairs4Split.badQAt 67 18 ++ (Pairs4Split.badQAt 67 19 ++ (Pairs4Split.badQAt 67 20 ++ (Pairs4Split.badQAt 67 21 ++ (Pairs4Split.badQAt 67 22 ++ (Pairs4Split.badQAt 67 23 ++ (Pairs4Split.badQAt 67 24 ++ (Pairs4Split.badQAt 67 25 ++ (Pairs4Split.badQAt 67 26 ++ (Pairs4Split.badQAt 67 27 ++ (Pairs4Split.badQAt 67 28 ++ (Pairs4Split.badQAt 67 29 ++ (Pairs4Split.badQAt 67 30 ++ (Pairs4Split.badQAt 67 31 ++ (Pairs4Split.badQAt 67 32 ++ (Pairs4Split.badQAt 67 33 ++ (Pairs4Split.badQAt 67 34 ++ (Pairs4Split.badQAt 67 35 ++ (Pairs4Split.badQAt 67 36 ++ (Pairs4Split.badQAt 67 37 ++ (Pairs4Split.badQAt 67 38 ++ (Pairs4Split.badQAt 67 39 ++ (Pairs4Split.badQAt 67 40 ++ (Pairs4Split.badQAt 67 41 ++ (Pairs4Split.badQAt 67 42 ++ (Pairs4Split.badQAt 67 43 ++ (Pairs4Split.badQAt 67 44 ++ (Pairs4Split.badQAt 67 45 ++ (Pairs4Split.badQAt 67 46 ++ (Pairs4Split.badQAt 67 47 ++ (Pairs4Split.badQAt 67 48 ++ (Pairs4Split.badQAt 67 49 ++ (Pairs4Split.badQAt 67 50 ++ (Pairs4Split.badQAt 67 51 ++ (Pairs4Split.badQAt 67 52 ++ (Pairs4Split.badQAt 67 53 ++ (Pairs4Split.badQAt 67 54 ++ (Pairs4Split.badQAt 67 55 ++ (Pairs4Split.badQAt 67 56 ++ (Pairs4Split.badQAt 67 57 ++ (Pairs4Split.badQAt 67 58 ++ (Pairs4Split.badQAt 67 59 ++ (Pairs4Split.badQAt 67 60 ++ (Pairs4Split.badQAt 67 61 ++ (Pairs4Split.badQAt 67 62 ++ (Pairs4Split.badQAt 67 63 ++ (Pairs4Split.badQAt 67 64 ++ (Pairs4Split.badQAt 67 65 ++ (Pairs4Split.badQAt 67 66 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = []
  rw [Pairs4kS1.x1, Pairs4kS1.x2, Pairs4kS1.x3, Pairs4kS1.x4, Pairs4kS1.x5, Pairs4kS1.x6, Pairs4kS1.x7, Pairs4kS1.x8, Pairs4kS1.x9, Pairs4kS1.x10, Pairs4kS1.x11, Pairs4kS2.x12, Pairs4kS2.x13, Pairs4kS2.x14, Pairs4kS2.x15, Pairs4kS2.x16, Pairs4kS2.x17, Pairs4kS2.x18, Pairs4kS2.x19, Pairs4kS2.x20, Pairs4kS2.x21, Pairs4kS2.x22, Pairs4kS3.x23, Pairs4kS3.x24, Pairs4kS3.x25, Pairs4kS3.x26, Pairs4kS3.x27, Pairs4kS3.x28, Pairs4kS3.x29, Pairs4kS3.x30, Pairs4kS3.x31, Pairs4kS3.x32, Pairs4kS3.x33, Pairs4kS4.x34, Pairs4kS4.x35, Pairs4kS4.x36, Pairs4kS4.x37, Pairs4kS4.x38, Pairs4kS4.x39, Pairs4kS4.x40, Pairs4kS4.x41, Pairs4kS4.x42, Pairs4kS4.x43, Pairs4kS4.x44, Pairs4kS5.x45, Pairs4kS5.x46, Pairs4kS5.x47, Pairs4kS5.x48, Pairs4kS5.x49, Pairs4kS5.x50, Pairs4kS5.x51, Pairs4kS5.x52, Pairs4kS5.x53, Pairs4kS5.x54, Pairs4kS5.x55, Pairs4kS6.x56, Pairs4kS6.x57, Pairs4kS6.x58, Pairs4kS6.x59, Pairs4kS6.x60, Pairs4kS6.x61, Pairs4kS6.x62, Pairs4kS6.x63, Pairs4kS6.x64, Pairs4kS6.x65, Pairs4kS6.x66]
  rfl

end Pairs4k

#print axioms Pairs4k.r67
