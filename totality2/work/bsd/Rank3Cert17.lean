/-
  bsd/Rank3Cert17.lean — T39 cycle 657 (goal G369): rank ≥ 3 for eight congruent curves n ∈ 54001–58000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert17
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (55279, (true, 78652, 1, 15691074), (false, 3420207, 8, 1673264103), (true, 85374411721, 1224, 6059125833583355)),
   (55510, (true, 59150, 1, 4968600), (true, 74725, 1, 13674675), (true, 6840414, 11, 3387012888)),
   (55549, (false, 6877, 1, 4571112), (true, 50820037489, 942, 2788059628529695), (true, 6059258800420081, 55212, 471476006811811532707255)),
   (56406, (true, 70602, 1, 11282544), (true, 73644, 1, 12848940), (true, 68544, 1, 10195920)),
   (56630, (true, 95830, 1, 23931600), (false, 19600, 1, 7438200), (true, 5294205, 1, 12180813225)),
   (56990, (false, 810, 1, 1621800), (true, 193210, 1, 81148200), (false, 4453699, 13, 18022029849)),
   (57310, (true, 89100, 1, 20364300), (false, 48400, 1, 6751800), (true, 95753790, 23, 888784010400)),
   (57715, (true, 91035, 1, 21241500), (false, 19600, 1, 7599900), (false, 56644, 1, 2633946))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 8 := rfl

end Rank3Cert17

#print axioms Rank3Cert17.on_curve
#print axioms Rank3Cert17.indep
#print axioms Rank3Cert17.count
