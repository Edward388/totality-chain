/-
  bsd/Rank3Cert12.lean — T39 cycle 574 (goal G288): rank ≥ 3 for 8 more congruent curves (n = 41151, 41181, 41230, 41309, 41582, 41943, 42029, 42486),
  three points whose 2-descent images with E[2] span order 32 (blocks 41001–43000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert12
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (41151, (false, 473, 1, 894916), (false, 3225, 1, 2329740), (true, 243049, 1, 118093220)),
   (41181, (true, 613312, 1, 479226664), (true, 103933, 1, 30764168), (true, 1936732, 3, 2645469134)),
   (41230, (false, 7595, 1, 3531675), (true, 126350, 1, 42453600), (true, 492480, 1, 344394000)),
   (41309, (false, 138269, 3, 128328580), (false, 186749, 17, 5158441680), (true, 349286910025, 1272, 202615719633579835)),
   (41582, (true, 41650, 1, 485520), (false, 6780862350, 1351, 6224696883442080), (true, 4930172204584225, 45194, 346121583960002637431535)),
   (41943, (true, 42025, 1, 537920), (true, 1302775, 1, 1486205720), (true, 3442857, 1, 6387725520)),
   (42029, (true, 1789333, 3, 2339425088), (true, 143936393, 2, 1726854022557), (false, 2598544, 17, 19126645980)),
   (42486, (true, 46818, 1, 4255848), (true, 63948, 1, 12086172), (false, 5475, 1, 3117465))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 8 := rfl

end Rank3Cert12

#print axioms Rank3Cert12.on_curve
#print axioms Rank3Cert12.indep
#print axioms Rank3Cert12.count
