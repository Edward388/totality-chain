/-
  bsd/Rank3Cert52.lean — T39 cycle 2054 (goal G871): rank ≥ 3 for 4 congruent curves n ∈ 170001–172000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert52
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (170430, (false, 2850, 1, 9097200), (true, 320346, 1, 153523656), (true, 622725, 1, 472648275)),
   (170526, (false, 1172, 1, 5837732), (false, 480534, 5, 2936405736), (true, 26429881, 12, 50254174675)),
   (170877, (true, 174748, 1, 15290450), (false, 112167, 2, 225812565), (false, 7882923, 7, 7924453020)),
   (171390, (true, 789525, 1, 684805275), (false, 121104, 1, 42204744), (false, 167334, 1, 15162264))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert52

#print axioms Rank3Cert52.on_curve
#print axioms Rank3Cert52.indep
#print axioms Rank3Cert52.count
