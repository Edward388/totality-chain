/-
  bsd/Rank3Cert64.lean — T39 (goal G289f-4h-8): rank ≥ 3 for the 11 congruent curves whose 2-Selmer group is two
  dimensions larger (Sha[2] classes), three points each whose 2-descent images with E[2] span order 32 (points from
  PARI ellrank, a2_sha2 31997169 — a search tool only; tools/sha2_to_r3.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert64
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (68839, (false, 1127, 1, 2310672), (true, 1825648, 1, 2464998228), (false, 485231, 5, 1150168728)),
   (80189, (false, 15317, 1, 9741612), (false, 538628, 3, 352532026), (true, 349704229, 65, 1620429481692)),
   (82205, (false, 60516, 1, 13686702), (false, 1845, 1, 3530100), (true, 111005, 1, 24853200)),
   (83845, (false, 16605, 1, 10590300), (true, 1279405, 3, 1168631200), (true, 61726689, 16, 454699366737)),
   (88502, (false, 15827, 1, 10954545), (true, 229900, 1, 101737020), (true, 306850, 1, 162753240)),
   (92045, (false, 59245, 1, 17146200), (false, 57600, 1, 17230800), (false, 16400, 1, 11598900)),
   (112326, (false, 74498, 1, 22945384), (false, 582, 1, 2709792), (true, 3613153, 4, 5958089297)),
   (116645, (false, 33124, 1, 20355426), (false, 1017005, 3, 262572200), (true, 578675845, 27, 13769328697300)),
   (125749, (true, 320437, 1, 166839504), (true, 4208893, 3, 8316772568), (true, 39418613, 17, 95861746968)),
   (142222, (true, 113777600, 1, 1213625837040), (false, 372287, 2, 262462335), (false, 78302, 3, 357504560)),
   (182005, (false, 142400, 1, 42773400), (false, 7134596, 11, 55651377642), (false, 4075844, 5, 4083481446))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 11 := rfl

end Rank3Cert64

#print axioms Rank3Cert64.on_curve
#print axioms Rank3Cert64.indep
#print axioms Rank3Cert64.count
