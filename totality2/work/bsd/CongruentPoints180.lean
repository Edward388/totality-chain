/-
  bsd/CongruentPoints180.lean — T39 goal G243: points for congruent curves in 34801–35000 with Tunnell A = 2B
  (n = 34806, 34827, 34833, 34845, 34851, 34874, 34881, 34891, 34903, 34910, 34921, 34935, 34945, 34949, 34951, 34958, 34959, 34989, 34998), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints180
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (34806, false, 6244213803, 1721, 8131236719797611),
   (34827, true, 183027, 1, 76871340),
   (34833, false, 1221008, 7, 1317845780),
   (34845, true, 12592845, 19, 2091507300),
   (34851, false, 28224, 1, 3434760),
   (34874, true, 314608, 3, 12112408),
   (34881, true, 19312447, 19, 64349073404),
   (34891, true, 640625, 4, 251519625),
   (34903, false, 4998143, 12, 1182075265),
   (34910, false, 28123290, 59, 626951481000),
   (34921, false, 2129623007, 276, 73562923486513),
   (34935, false, 32400, 1, 2351700),
   (34945, true, 8421745, 3, 24423060500),
   (34949, true, 229005176928889, 76270, 1595181340307229774213),
   (34951, false, 28224, 1, 3463320),
   (34958, true, 56133, 1, 10405395),
   (34959, true, 68241, 1, 15309720),
   (34989, true, 35643, 1, 1283148),
   (34998, false, 21218, 3, 45777320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints180

#print axioms CongruentPoints180.on_curve
#print axioms CongruentPoints180.indep
#print axioms CongruentPoints180.count
