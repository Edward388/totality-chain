/-
  hodge/Pairs4o.lean — T41 (goal G529b, finite path, Kamiak): Pairs4 extended to the prime p = 83: every
  balanced length-4 character of the degree-83 Fermat surface is a union of two complementary pairs. The single rfl
  ran out of memory at 64G, so the check is split by the first entry (Pairs4Split.badQ_split) into the pieces
  hodge/Pairs4oS1 … S8, each rfl.

  Lean 4 core plus hodge/Pairs4Split, hodge/Pairs4oS1–S8.
-/
import hodge.Pairs4Split
import hodge.Pairs4oS1
import hodge.Pairs4oS2
import hodge.Pairs4oS3
import hodge.Pairs4oS4
import hodge.Pairs4oS5
import hodge.Pairs4oS6
import hodge.Pairs4oS7
import hodge.Pairs4oS8

namespace Pairs4o

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r83 : Pairs4.badQ 83 = [] := by
  rw [Pairs4Split.badQ_split]
  show Pairs4Split.badQAt 83 1 ++ (Pairs4Split.badQAt 83 2 ++ (Pairs4Split.badQAt 83 3 ++ (Pairs4Split.badQAt 83 4 ++ (Pairs4Split.badQAt 83 5 ++ (Pairs4Split.badQAt 83 6 ++ (Pairs4Split.badQAt 83 7 ++ (Pairs4Split.badQAt 83 8 ++ (Pairs4Split.badQAt 83 9 ++ (Pairs4Split.badQAt 83 10 ++ (Pairs4Split.badQAt 83 11 ++ (Pairs4Split.badQAt 83 12 ++ (Pairs4Split.badQAt 83 13 ++ (Pairs4Split.badQAt 83 14 ++ (Pairs4Split.badQAt 83 15 ++ (Pairs4Split.badQAt 83 16 ++ (Pairs4Split.badQAt 83 17 ++ (Pairs4Split.badQAt 83 18 ++ (Pairs4Split.badQAt 83 19 ++ (Pairs4Split.badQAt 83 20 ++ (Pairs4Split.badQAt 83 21 ++ (Pairs4Split.badQAt 83 22 ++ (Pairs4Split.badQAt 83 23 ++ (Pairs4Split.badQAt 83 24 ++ (Pairs4Split.badQAt 83 25 ++ (Pairs4Split.badQAt 83 26 ++ (Pairs4Split.badQAt 83 27 ++ (Pairs4Split.badQAt 83 28 ++ (Pairs4Split.badQAt 83 29 ++ (Pairs4Split.badQAt 83 30 ++ (Pairs4Split.badQAt 83 31 ++ (Pairs4Split.badQAt 83 32 ++ (Pairs4Split.badQAt 83 33 ++ (Pairs4Split.badQAt 83 34 ++ (Pairs4Split.badQAt 83 35 ++ (Pairs4Split.badQAt 83 36 ++ (Pairs4Split.badQAt 83 37 ++ (Pairs4Split.badQAt 83 38 ++ (Pairs4Split.badQAt 83 39 ++ (Pairs4Split.badQAt 83 40 ++ (Pairs4Split.badQAt 83 41 ++ (Pairs4Split.badQAt 83 42 ++ (Pairs4Split.badQAt 83 43 ++ (Pairs4Split.badQAt 83 44 ++ (Pairs4Split.badQAt 83 45 ++ (Pairs4Split.badQAt 83 46 ++ (Pairs4Split.badQAt 83 47 ++ (Pairs4Split.badQAt 83 48 ++ (Pairs4Split.badQAt 83 49 ++ (Pairs4Split.badQAt 83 50 ++ (Pairs4Split.badQAt 83 51 ++ (Pairs4Split.badQAt 83 52 ++ (Pairs4Split.badQAt 83 53 ++ (Pairs4Split.badQAt 83 54 ++ (Pairs4Split.badQAt 83 55 ++ (Pairs4Split.badQAt 83 56 ++ (Pairs4Split.badQAt 83 57 ++ (Pairs4Split.badQAt 83 58 ++ (Pairs4Split.badQAt 83 59 ++ (Pairs4Split.badQAt 83 60 ++ (Pairs4Split.badQAt 83 61 ++ (Pairs4Split.badQAt 83 62 ++ (Pairs4Split.badQAt 83 63 ++ (Pairs4Split.badQAt 83 64 ++ (Pairs4Split.badQAt 83 65 ++ (Pairs4Split.badQAt 83 66 ++ (Pairs4Split.badQAt 83 67 ++ (Pairs4Split.badQAt 83 68 ++ (Pairs4Split.badQAt 83 69 ++ (Pairs4Split.badQAt 83 70 ++ (Pairs4Split.badQAt 83 71 ++ (Pairs4Split.badQAt 83 72 ++ (Pairs4Split.badQAt 83 73 ++ (Pairs4Split.badQAt 83 74 ++ (Pairs4Split.badQAt 83 75 ++ (Pairs4Split.badQAt 83 76 ++ (Pairs4Split.badQAt 83 77 ++ (Pairs4Split.badQAt 83 78 ++ (Pairs4Split.badQAt 83 79 ++ (Pairs4Split.badQAt 83 80 ++ (Pairs4Split.badQAt 83 81 ++ (Pairs4Split.badQAt 83 82 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = []
  rw [Pairs4oS1.x1, Pairs4oS1.x2, Pairs4oS1.x3, Pairs4oS1.x4, Pairs4oS1.x5, Pairs4oS1.x6, Pairs4oS1.x7, Pairs4oS1.x8, Pairs4oS1.x9, Pairs4oS1.x10, Pairs4oS1.x11, Pairs4oS2.x12, Pairs4oS2.x13, Pairs4oS2.x14, Pairs4oS2.x15, Pairs4oS2.x16, Pairs4oS2.x17, Pairs4oS2.x18, Pairs4oS2.x19, Pairs4oS2.x20, Pairs4oS2.x21, Pairs4oS2.x22, Pairs4oS3.x23, Pairs4oS3.x24, Pairs4oS3.x25, Pairs4oS3.x26, Pairs4oS3.x27, Pairs4oS3.x28, Pairs4oS3.x29, Pairs4oS3.x30, Pairs4oS3.x31, Pairs4oS3.x32, Pairs4oS3.x33, Pairs4oS4.x34, Pairs4oS4.x35, Pairs4oS4.x36, Pairs4oS4.x37, Pairs4oS4.x38, Pairs4oS4.x39, Pairs4oS4.x40, Pairs4oS4.x41, Pairs4oS4.x42, Pairs4oS4.x43, Pairs4oS4.x44, Pairs4oS5.x45, Pairs4oS5.x46, Pairs4oS5.x47, Pairs4oS5.x48, Pairs4oS5.x49, Pairs4oS5.x50, Pairs4oS5.x51, Pairs4oS5.x52, Pairs4oS5.x53, Pairs4oS5.x54, Pairs4oS5.x55, Pairs4oS6.x56, Pairs4oS6.x57, Pairs4oS6.x58, Pairs4oS6.x59, Pairs4oS6.x60, Pairs4oS6.x61, Pairs4oS6.x62, Pairs4oS6.x63, Pairs4oS6.x64, Pairs4oS6.x65, Pairs4oS6.x66, Pairs4oS7.x67, Pairs4oS7.x68, Pairs4oS7.x69, Pairs4oS7.x70, Pairs4oS7.x71, Pairs4oS7.x72, Pairs4oS7.x73, Pairs4oS7.x74, Pairs4oS7.x75, Pairs4oS7.x76, Pairs4oS7.x77, Pairs4oS8.x78, Pairs4oS8.x79, Pairs4oS8.x80, Pairs4oS8.x81, Pairs4oS8.x82]
  rfl

end Pairs4o

#print axioms Pairs4o.r83
