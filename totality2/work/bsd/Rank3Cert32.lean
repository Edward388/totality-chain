/-
  bsd/Rank3Cert32.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 10 congruent curves n ∈ 103670–112326,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert32
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (103670, (false, 2420, 1, 5098500), (false, 78400, 1, 18992400), (true, 260470, 1, 121951200)),
   (103727, (true, 957177, 1, 930943260), (true, 7102225, 6, 16100120465), (true, 7045738493161, 5090, 17288249815251943341)),
   (104006, (false, 38, 1, 641136), (false, 322, 1, 1866312), (true, 208658, 1, 82628568)),
   (105735, (false, 735, 1, 2866500), (true, 474721, 1, 318866444), (true, 779100, 1, 681322950)),
   (106711, (true, 16265089, 7, 62115056100), (true, 31508225, 16, 88128293505), (false, 54286529, 31, 641024509620)),
   (108717, (true, 141267, 1, 33904080), (true, 323733, 1, 173498940), (true, 41440273, 16, 197650662265)),
   (110589, (true, 111747, 1, 5363856), (true, 710734273, 48, 17688431996767), (true, 415783804969, 252, 268064555999170645)),
   (110805, (true, 310005, 1, 161202600), (true, 427645, 1, 270106100), (true, 299105079025, 322, 163461348425585825)),
   (112119, (true, 552727, 1, 402385256), (true, 303753, 1, 155588112), (true, 108097609, 17, 1072211419000)),
   (112326, (false, 582, 1, 2709792), (true, 169362, 1, 52163496), (true, 142572, 1, 33153876))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert32

#print axioms Rank3Cert32.on_curve
#print axioms Rank3Cert32.indep
#print axioms Rank3Cert32.count
