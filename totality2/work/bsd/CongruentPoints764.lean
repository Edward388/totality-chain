/-
  bsd/CongruentPoints764.lean — T39 goal G847: points for congruent curves in 151601–151800 with Tunnell A = 2B
  (n = 151630, 151646, 151679, 151707, 151715, 151721, 151759, 151769, 151790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints764
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (151630, false, 130331, 1, 27976797),
   (151646, true, 57034652432641, 19348, 41607251075147476095),
   (151679, true, 23692721745289, 1679, 115305943449520751580),
   (151707, true, 1547655349173024961, 2563080, 1473020078820433230005492959),
   (151715, true, 48457771, 17, 143628833244),
   (151721, true, 14596782525951025, 309969, 90682527007634460847660),
   (151759, true, 908209, 1, 853354320),
   (151769, true, 2870222442844849, 12789, 153764857984004230485320),
   (151790, false, 7083734, 17, 115221795864)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints764

#print axioms CongruentPoints764.on_curve
#print axioms CongruentPoints764.indep
#print axioms CongruentPoints764.count
