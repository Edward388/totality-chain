/-
  bsd/CongruentPoints129.lean — T39 goal G188: points for congruent curves in 24601–24800 with Tunnell A = 2B
  (n = 24610, 24627, 24630, 24634, 24645, 24653, 24654, 24655, 24679, 24695, 24701, 24727, 24735, 24765, 24785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints129
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (24610, false, 3726, 5, 37554768),
   (24627, true, 31827, 1, 3596760),
   (24630, false, 2304, 1, 1177056),
   (24634, true, 38348997241, 182, 7508145590196525),
   (24645, false, 695795, 13, 3425388400),
   (24653, true, 5602372801, 440, 219586640679201),
   (24654, false, 5649821583, 1684, 5238009334167561),
   (24655, true, 178089025, 82, 868206816825),
   (24679, true, 238918849, 63, 3368343378140),
   (24695, true, 11088055, 19, 21954348900),
   (24701, true, 1092252821881, 712, 1141448235343319475),
   (24727, true, 10347975625, 348, 1007608272465275),
   (24735, true, 85007399789281225, 537298, 24697183643920847669284675),
   (24765, true, 9435465, 16, 21465682875),
   (24785, true, 87309308163025, 58672, 173157577963046079975)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints129

#print axioms CongruentPoints129.on_curve
#print axioms CongruentPoints129.indep
#print axioms CongruentPoints129.count
