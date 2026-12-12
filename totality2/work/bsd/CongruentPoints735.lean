/-
  bsd/CongruentPoints735.lean — T39 goal G844: points for congruent curves in 145801–146000 with Tunnell A = 2B
  (n = 145815, 145826, 145859, 145865, 145882, 145957, 145977, 145981, 145982), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints735
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (145815, true, 71869447432225, 18889, 420347744314003074700),
   (145826, true, 3904555308846481, 138138, 171152570522989243998055),
   (145859, false, 32849375, 24, 443192548175),
   (145865, true, 143505185803225, 24147, 1384647285544968538700),
   (145882, true, 2867062, 3, 4315682800),
   (145957, true, 379746397933, 1263, 184870024870871060),
   (145977, true, 151355100, 7, 1859987688390),
   (145981, true, 45616288861, 145, 9720634981755984),
   (145982, true, 1134018, 1, 1197571200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints735

#print axioms CongruentPoints735.on_curve
#print axioms CongruentPoints735.indep
#print axioms CongruentPoints735.count
