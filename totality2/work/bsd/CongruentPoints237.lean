/-
  bsd/CongruentPoints237.lean — T39 goal G307: points for congruent curves in 46201–46400 with Tunnell A = 2B
  (n = 46213, 46221, 46230, 46246, 46254, 46274, 46319, 46326, 46330, 46365, 46379), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints237
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (46213, false, 4983493, 31, 98515101840),
   (46221, false, 291597, 17, 7211493288),
   (46230, true, 5162350, 9, 8073915400),
   (46246, false, 51842, 9, 852822152),
   (46254, true, 132613104, 7, 1526919792840),
   (46274, false, 28224, 1, 6160560),
   (46319, true, 821794827841, 3735, 460301991401611736),
   (46326, true, 25548789, 17, 109987536645),
   (46330, true, 19690209, 16, 69743373777),
   (46365, true, 107989365, 7, 1121954773500),
   (46379, false, 171, 1, 606480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints237

#print axioms CongruentPoints237.on_curve
#print axioms CongruentPoints237.indep
#print axioms CongruentPoints237.count
