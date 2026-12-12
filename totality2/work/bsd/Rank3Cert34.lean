/-
  bsd/Rank3Cert34.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 6 congruent curves n ∈ 123222–125749,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert34
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (123222, (false, 528, 1, 2831400), (true, 39436914, 5, 246902427288), (false, 1862982, 13, 28309644000)),
   (123510, (true, 192246, 1, 64594656), (false, 15210, 1, 15116400), (true, 672296076, 5, 17431561160676)),
   (123710, (false, 50179, 1, 25329831), (true, 2289169, 4, 1739903097), (true, 102086649, 22, 835418895507)),
   (124670, (false, 6370, 1, 9937200), (true, 532350, 1, 377613600), (false, 3111696, 5, 312972408)),
   (124815, (false, 85860, 1, 26545050), (true, 59059225, 8, 449699340925), (true, 127358400, 7, 1435621847400)),
   (125749, (true, 320437, 1, 166839504), (false, 33813, 1, 22271496), (false, 45968, 3, 242446724))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 6 := rfl

end Rank3Cert34

#print axioms Rank3Cert34.on_curve
#print axioms Rank3Cert34.indep
#print axioms Rank3Cert34.count
