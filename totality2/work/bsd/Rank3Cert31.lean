/-
  bsd/Rank3Cert31.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 10 congruent curves n ∈ 92045–103309,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert31
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (92045, (false, 57600, 1, 17230800), (false, 16400, 1, 11598900), (false, 59245, 1, 17146200)),
   (92157, (false, 5525, 1, 6837740), (true, 184093, 1, 68377400), (false, 2941952, 419, 27750713816800)),
   (93126, (false, 1922, 1, 4081832), (true, 454674, 1, 300084840), (true, 361548, 1, 210059388)),
   (94655, (false, 48400, 1, 17895900), (true, 191455, 1, 72817800), (true, 51439140399940225, 268398, 11563544039594308100316775)),
   (95095, (false, 4004, 1, 6012006), (true, 455455, 1, 300600300), (false, 228095, 6, 1631368025)),
   (99231, (true, 607600, 1, 467257420), (true, 205953, 1, 81901512), (true, 310497, 1, 163942416)),
   (99309, (true, 271803, 1, 131906628), (true, 5744109, 1, 13764774240), (false, 345744, 5, 1445617404)),
   (99645, (false, 44100, 1, 18764550), (false, 99099, 1, 3279276), (false, 70980, 1, 18632250)),
   (100711, (true, 286273, 1, 143377572), (true, 1269710689, 18, 45228658140055), (true, 53872731025, 6, 12504130206240815)),
   (103309, (true, 5736688, 1, 13737933588), (true, 3771297, 4, 6582850959), (true, 1124998681, 104, 4381088692605))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert31

#print axioms Rank3Cert31.on_curve
#print axioms Rank3Cert31.indep
#print axioms Rank3Cert31.count
