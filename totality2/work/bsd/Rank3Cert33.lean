/-
  bsd/Rank3Cert33.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 10 congruent curves n ∈ 113919–120694,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert33
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (113919, (true, 629031, 1, 490644180), (true, 900601, 2, 737197435), (false, 3268967, 6, 4477470283)),
   (114086, (true, 128122, 1, 20870256), (true, 1507072, 3, 1354292576), (false, 348103, 2, 174099891)),
   (114294, (false, 11094, 1, 11981520), (true, 136482, 1, 27557496), (false, 257762, 3, 505584008)),
   (115102, (false, 96148, 1, 19620900), (true, 4501793, 4, 8715827505), (true, 68699817, 14, 537843023115)),
   (115702, (true, 124002, 1, 15706920), (false, 542882, 3, 654730280), (true, 127093750, 1, 1432801776000)),
   (116645, (false, 33124, 1, 20355426), (false, 86756, 1, 22965822), (false, 1017005, 3, 262572200)),
   (119094, (true, 127308, 1, 16051932), (true, 133206, 1, 21777840), (false, 11052282, 11, 30741434208)),
   (119255, (true, 180625, 1, 57655500), (true, 478975, 1, 321050100), (true, 6063705, 7, 3987423600)),
   (120414, (true, 212268, 1, 80538948), (true, 156282, 1, 39383064), (true, 146461, 1, 31907575)),
   (120694, (true, 153328, 1, 37028712), (false, 176967, 2, 188955123), (false, 62678, 97, 284306450736))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert33

#print axioms Rank3Cert33.on_curve
#print axioms Rank3Cert33.indep
#print axioms Rank3Cert33.count
