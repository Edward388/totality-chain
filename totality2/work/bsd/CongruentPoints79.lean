/-
  bsd/CongruentPoints79.lean — T39 goal G133: points for congruent curves in 14601–14800 with Tunnell A = 2B
  (n = 14603, 14606, 14610, 14615, 14630, 14637, 14645, 14649, 14658, 14662, 14685, 14705, 14719, 14722, 14726, 14763, 14766, 14790, 14794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints79
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (14603, true, 99188951203225, 25016, 983657331608525757885),
   (14606, false, 184777236, 113, 344186629500),
   (14610, false, 79350, 7, 200417400),
   (14615, true, 615636390625, 3081, 470618770946682500),
   (14630, true, 183920, 1, 78625800),
   (14637, true, 10201989, 5, 32564748888),
   (14645, false, 484, 1, 322014),
   (14649, true, 3764793, 16, 643779603),
   (14658, true, 3669708, 1, 7029813420),
   (14662, false, 4434242, 753, 17506236907880),
   (14685, true, 784179, 7, 276031008),
   (14705, false, 1936, 1, 641388),
   (14719, true, 18081, 1, 1412040),
   (14722, true, 801378, 7, 312448800),
   (14726, true, 1465237, 9, 1030061611),
   (14763, true, 8968323, 23, 13204130940),
   (14766, true, 24909, 1, 3166065),
   (14790, true, 4289100, 13, 7218555300),
   (14794, false, 909194, 49, 33858190080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints79

#print axioms CongruentPoints79.on_curve
#print axioms CongruentPoints79.indep
#print axioms CongruentPoints79.count
