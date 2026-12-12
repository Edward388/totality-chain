/-
  bsd/CongruentPoints206.lean — T39 goal G272: points for congruent curves in 40001–40200 with Tunnell A = 2B
  (n = 40001, 40006, 40015, 40029, 40038, 40081, 40085, 40110, 40137, 40165, 40166, 40177, 40190, 40195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints206
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (40001, true, 2007889, 6, 1982744335),
   (40006, true, 75186214, 41, 291530355360),
   (40015, true, 12969793225, 39, 1477048638081700),
   (40029, true, 1471369, 6, 360485405),
   (40038, false, 363, 1, 762795),
   (40081, false, 3600, 1, 2395140),
   (40085, true, 464367288025, 3286, 114627617315661525),
   (40110, true, 45623040, 17, 298047420000),
   (40137, false, 764048, 11, 4192262900),
   (40165, true, 2225141, 7, 1548698136),
   (40166, true, 3032533, 3, 5243249557),
   (40177, true, 11565927025, 383, 1070259415426320),
   (40190, false, 14616810, 41, 252174912600),
   (40195, true, 337273225, 58, 5674454154525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints206

#print axioms CongruentPoints206.on_curve
#print axioms CongruentPoints206.indep
#print axioms CongruentPoints206.count
