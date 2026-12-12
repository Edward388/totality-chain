/-
  bsd/CongruentPoints416.lean — T39 goal G632: points for congruent curves in 82001–82200 with Tunnell A = 2B
  (n = 82005, 82023, 82041, 82042, 82045, 82061, 82095, 82099, 82110, 82121, 82181), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints416
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (82005, true, 12476475, 7, 41721332400),
   (82023, true, 19373673, 7, 83419114680),
   (82041, true, 174087, 1, 64064016),
   (82042, true, 208658, 1, 87636360),
   (82045, false, 6400, 1, 6543600),
   (82061, true, 1086652, 3, 830910934),
   (82095, true, 4119198720, 197, 167573141517600),
   (82099, true, 555025, 2, 333348015),
   (82110, true, 84525, 1, 5832225),
   (82121, true, 42023770009, 102, 8612966138873525),
   (82181, true, 28023721, 10, 141828051981)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints416

#print axioms CongruentPoints416.on_curve
#print axioms CongruentPoints416.indep
#print axioms CongruentPoints416.count
