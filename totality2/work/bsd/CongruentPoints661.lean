/-
  bsd/CongruentPoints661.lean — T39 goal G836: points for congruent curves in 131001–131200 with Tunnell A = 2B
  (n = 131019, 131021, 131054, 131055, 131070, 131074, 131087, 131189, 131190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints661
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (131019, true, 2828469, 1, 4751827920),
   (131021, true, 61972933, 9, 480662068348),
   (131054, true, 7619854, 1, 21030797040),
   (131055, true, 86307643187640625, 450613, 24120284567377397776977500),
   (131070, true, 2245666, 1, 3359516336),
   (131074, false, 1024, 1, 4194240),
   (131087, false, 314721, 5, 1829997708),
   (131189, false, 93636, 1, 28116810),
   (131190, false, 28224, 1, 21523824)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints661

#print axioms CongruentPoints661.on_curve
#print axioms CongruentPoints661.indep
#print axioms CongruentPoints661.count
