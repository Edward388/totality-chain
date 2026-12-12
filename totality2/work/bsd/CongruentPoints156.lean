/-
  bsd/CongruentPoints156.lean — T39 goal G218: points for congruent curves in 30001–30200 with Tunnell A = 2B
  (n = 30009, 30019, 30030, 30039, 30071, 30081, 30107, 30126, 30149, 30189, 30199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints156
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (30009, false, 15876, 5, 94507182),
   (30019, true, 1858131, 7, 1547628720),
   (30030, true, 80850, 1, 21344400),
   (30039, true, 147033, 2, 32494293),
   (30071, true, 533656201, 113, 8561434812840),
   (30081, false, 161710239, 113, 4430501490240),
   (30107, true, 343101276, 95, 3880515237774),
   (30126, false, 587814, 5, 361004184),
   (30149, false, 1471972, 7, 152100318),
   (30189, true, 940992, 1, 912336984),
   (30199, true, 2897991889, 308, 23544770443545)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints156

#print axioms CongruentPoints156.on_curve
#print axioms CongruentPoints156.indep
#print axioms CongruentPoints156.count
