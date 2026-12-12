/-
  bsd/Rank3Cert9.lean — T39 cycle 541 (goal G255): rank ≥ 3 for 5 more congruent curves (n = 35269, 35286, 35719, 36366, 36519),
  three points whose 2-descent images with E[2] span order 32 (blocks 35001–37000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert9
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (35269, (true, 229957, 1, 108968496), (true, 8160773569, 318, 663088354164665), (true, 958736412513961, 21588, 29681442157646185021205)),
   (35286, (false, 14400, 1, 3865680), (false, 192027, 13, 2611830573), (false, 41896496883, 1091, 603911412838431)),
   (35719, (false, 33856, 1, 2094840), (true, 11013872, 13, 30572901156), (true, 4866175695481, 11249, 3977018546355334920)),
   (36366, (false, 2166, 1, 1689480), (false, 5684, 1, 2708020), (false, 4598, 1, 2446136)),
   (36519, (true, 38332, 1, 2280754), (true, 82908, 1, 21431718), (true, 5129152, 3, 11592440776))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 5 := rfl

end Rank3Cert9

#print axioms Rank3Cert9.on_curve
#print axioms Rank3Cert9.indep
#print axioms Rank3Cert9.count
