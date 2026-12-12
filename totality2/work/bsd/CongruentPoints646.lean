/-
  bsd/CongruentPoints646.lean — T39 goal G835: points for congruent curves in 128001–128200 with Tunnell A = 2B
  (n = 128002, 128005, 128030, 128055, 128057, 128129), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints646
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (128002, true, 9077630912, 113, 850750872076560),
   (128005, false, 1600, 1, 5119800),
   (128030, true, 3706605, 1, 7131899775),
   (128055, true, 75513662159085049, 180649, 20719165169980578440639368),
   (128057, true, 8399539201, 145, 729190047800676),
   (128129, true, 68840209, 23, 99844770480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints646

#print axioms CongruentPoints646.on_curve
#print axioms CongruentPoints646.indep
#print axioms CongruentPoints646.count
