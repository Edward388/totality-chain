/-
  hodge/Pairs4n.lean — T41 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 79: every
  balanced length-4 character of the degree-79 Fermat surface is a union of two complementary pairs. The single rfl
  ran out of memory at 64G, so the check is split by the first entry (Pairs4Split.badQ_split) into the pieces
  hodge/Pairs4nS1 … S8, each rfl.

  Lean 4 core plus hodge/Pairs4Split, hodge/Pairs4nS1–S8.
-/
import hodge.Pairs4Split
import hodge.Pairs4nS1
import hodge.Pairs4nS2
import hodge.Pairs4nS3
import hodge.Pairs4nS4
import hodge.Pairs4nS5
import hodge.Pairs4nS6
import hodge.Pairs4nS7
import hodge.Pairs4nS8

namespace Pairs4n

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r79 : Pairs4.badQ 79 = [] := by
  rw [Pairs4Split.badQ_split]
  show Pairs4Split.badQAt 79 1 ++ (Pairs4Split.badQAt 79 2 ++ (Pairs4Split.badQAt 79 3 ++ (Pairs4Split.badQAt 79 4 ++ (Pairs4Split.badQAt 79 5 ++ (Pairs4Split.badQAt 79 6 ++ (Pairs4Split.badQAt 79 7 ++ (Pairs4Split.badQAt 79 8 ++ (Pairs4Split.badQAt 79 9 ++ (Pairs4Split.badQAt 79 10 ++ (Pairs4Split.badQAt 79 11 ++ (Pairs4Split.badQAt 79 12 ++ (Pairs4Split.badQAt 79 13 ++ (Pairs4Split.badQAt 79 14 ++ (Pairs4Split.badQAt 79 15 ++ (Pairs4Split.badQAt 79 16 ++ (Pairs4Split.badQAt 79 17 ++ (Pairs4Split.badQAt 79 18 ++ (Pairs4Split.badQAt 79 19 ++ (Pairs4Split.badQAt 79 20 ++ (Pairs4Split.badQAt 79 21 ++ (Pairs4Split.badQAt 79 22 ++ (Pairs4Split.badQAt 79 23 ++ (Pairs4Split.badQAt 79 24 ++ (Pairs4Split.badQAt 79 25 ++ (Pairs4Split.badQAt 79 26 ++ (Pairs4Split.badQAt 79 27 ++ (Pairs4Split.badQAt 79 28 ++ (Pairs4Split.badQAt 79 29 ++ (Pairs4Split.badQAt 79 30 ++ (Pairs4Split.badQAt 79 31 ++ (Pairs4Split.badQAt 79 32 ++ (Pairs4Split.badQAt 79 33 ++ (Pairs4Split.badQAt 79 34 ++ (Pairs4Split.badQAt 79 35 ++ (Pairs4Split.badQAt 79 36 ++ (Pairs4Split.badQAt 79 37 ++ (Pairs4Split.badQAt 79 38 ++ (Pairs4Split.badQAt 79 39 ++ (Pairs4Split.badQAt 79 40 ++ (Pairs4Split.badQAt 79 41 ++ (Pairs4Split.badQAt 79 42 ++ (Pairs4Split.badQAt 79 43 ++ (Pairs4Split.badQAt 79 44 ++ (Pairs4Split.badQAt 79 45 ++ (Pairs4Split.badQAt 79 46 ++ (Pairs4Split.badQAt 79 47 ++ (Pairs4Split.badQAt 79 48 ++ (Pairs4Split.badQAt 79 49 ++ (Pairs4Split.badQAt 79 50 ++ (Pairs4Split.badQAt 79 51 ++ (Pairs4Split.badQAt 79 52 ++ (Pairs4Split.badQAt 79 53 ++ (Pairs4Split.badQAt 79 54 ++ (Pairs4Split.badQAt 79 55 ++ (Pairs4Split.badQAt 79 56 ++ (Pairs4Split.badQAt 79 57 ++ (Pairs4Split.badQAt 79 58 ++ (Pairs4Split.badQAt 79 59 ++ (Pairs4Split.badQAt 79 60 ++ (Pairs4Split.badQAt 79 61 ++ (Pairs4Split.badQAt 79 62 ++ (Pairs4Split.badQAt 79 63 ++ (Pairs4Split.badQAt 79 64 ++ (Pairs4Split.badQAt 79 65 ++ (Pairs4Split.badQAt 79 66 ++ (Pairs4Split.badQAt 79 67 ++ (Pairs4Split.badQAt 79 68 ++ (Pairs4Split.badQAt 79 69 ++ (Pairs4Split.badQAt 79 70 ++ (Pairs4Split.badQAt 79 71 ++ (Pairs4Split.badQAt 79 72 ++ (Pairs4Split.badQAt 79 73 ++ (Pairs4Split.badQAt 79 74 ++ (Pairs4Split.badQAt 79 75 ++ (Pairs4Split.badQAt 79 76 ++ (Pairs4Split.badQAt 79 77 ++ (Pairs4Split.badQAt 79 78 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = []
  rw [Pairs4nS1.x1, Pairs4nS1.x2, Pairs4nS1.x3, Pairs4nS1.x4, Pairs4nS1.x5, Pairs4nS1.x6, Pairs4nS1.x7, Pairs4nS1.x8, Pairs4nS1.x9, Pairs4nS1.x10, Pairs4nS1.x11, Pairs4nS2.x12, Pairs4nS2.x13, Pairs4nS2.x14, Pairs4nS2.x15, Pairs4nS2.x16, Pairs4nS2.x17, Pairs4nS2.x18, Pairs4nS2.x19, Pairs4nS2.x20, Pairs4nS2.x21, Pairs4nS2.x22, Pairs4nS3.x23, Pairs4nS3.x24, Pairs4nS3.x25, Pairs4nS3.x26, Pairs4nS3.x27, Pairs4nS3.x28, Pairs4nS3.x29, Pairs4nS3.x30, Pairs4nS3.x31, Pairs4nS3.x32, Pairs4nS3.x33, Pairs4nS4.x34, Pairs4nS4.x35, Pairs4nS4.x36, Pairs4nS4.x37, Pairs4nS4.x38, Pairs4nS4.x39, Pairs4nS4.x40, Pairs4nS4.x41, Pairs4nS4.x42, Pairs4nS4.x43, Pairs4nS4.x44, Pairs4nS5.x45, Pairs4nS5.x46, Pairs4nS5.x47, Pairs4nS5.x48, Pairs4nS5.x49, Pairs4nS5.x50, Pairs4nS5.x51, Pairs4nS5.x52, Pairs4nS5.x53, Pairs4nS5.x54, Pairs4nS5.x55, Pairs4nS6.x56, Pairs4nS6.x57, Pairs4nS6.x58, Pairs4nS6.x59, Pairs4nS6.x60, Pairs4nS6.x61, Pairs4nS6.x62, Pairs4nS6.x63, Pairs4nS6.x64, Pairs4nS6.x65, Pairs4nS6.x66, Pairs4nS7.x67, Pairs4nS7.x68, Pairs4nS7.x69, Pairs4nS7.x70, Pairs4nS7.x71, Pairs4nS7.x72, Pairs4nS7.x73, Pairs4nS7.x74, Pairs4nS7.x75, Pairs4nS7.x76, Pairs4nS7.x77, Pairs4nS8.x78]
  rfl

end Pairs4n

#print axioms Pairs4n.r79
