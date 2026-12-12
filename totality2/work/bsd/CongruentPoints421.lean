/-
  bsd/CongruentPoints421.lean — T39 goal G639: points for congruent curves in 83001–83200 with Tunnell A = 2B
  (n = 83085, 83089, 83091, 83111, 83129, 83135, 83139, 83143, 83157, 83159, 83174, 83190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints421
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (83085, false, 14007725, 13, 3635558900),
   (83089, true, 2136814734268939729, 3669919, 2660955832944438888297290640),
   (83091, false, 3988227, 7, 1635664248),
   (83111, true, 89383, 1, 9833712),
   (83129, true, 71241553, 4, 601207465767),
   (83135, true, 318259581025, 597, 178764741802150100),
   (83139, false, 16058259, 25, 198032771664),
   (83143, true, 93025, 1, 12725820),
   (83157, false, 741865563, 803, 1460329771003740),
   (83159, true, 5534937, 7, 8812721184),
   (83174, false, 12629163924, 1649, 25376869875382740),
   (83190, true, 104076, 1, 20175876)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints421

#print axioms CongruentPoints421.on_curve
#print axioms CongruentPoints421.indep
#print axioms CongruentPoints421.count
