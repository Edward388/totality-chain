/-
  bsd/CongruentPoints259.lean — T39 goal G331: points for congruent curves in 50601–50800 with Tunnell A = 2B
  (n = 50605, 50609, 50622, 50626, 50629, 50654, 50685, 50687, 50689, 50691, 50694, 50711, 50718, 50765, 50799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints259
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (50605, true, 2243443225, 158, 87811982486475),
   (50609, true, 52441, 1, 3146460),
   (50622, true, 10807212, 11, 29270519460),
   (50626, true, 24992416185229716721, 18546052, 89625144953288732180535591735),
   (50629, false, 900, 1, 1518630),
   (50654, true, 165292, 1, 63968004),
   (50685, true, 68125, 1, 11881000),
   (50687, true, 748835179711609, 35145, 20420020682340307177148),
   (50689, false, 3600, 1, 3033660),
   (50691, true, 230187, 1, 107727516),
   (50694, true, 147798357, 53, 481210336341),
   (50711, true, 811801, 4, 23664765),
   (50718, true, 206082, 1, 90676080),
   (50765, false, 5542160, 19, 41122922100),
   (50799, true, 4068225, 2, 8195303655)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints259

#print axioms CongruentPoints259.on_curve
#print axioms CongruentPoints259.indep
#print axioms CongruentPoints259.count
