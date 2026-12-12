/-
  bsd/CongruentPoints388.lean — T39 goal G595: points for congruent curves in 76401–76600 with Tunnell A = 2B
  (n = 76406, 76415, 76457, 76465, 76479, 76494, 76499, 76501, 76503, 76537, 76551, 76555, 76570), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints388
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (76406, false, 446292, 17, 14748441708),
   (76415, true, 243049, 1, 113746932),
   (76457, false, 781456, 5, 1542034572),
   (76465, false, 38025, 1, 12936300),
   (76479, true, 474721, 1, 322810280),
   (76494, true, 34218316, 17, 152784780940),
   (76499, true, 1606447246849, 3576, 1615048413572907775),
   (76501, true, 1060424193361, 1244, 1085165343759005145),
   (76503, true, 22882048, 3, 109407133360),
   (76537, false, 714025, 73, 344645965560),
   (76551, true, 8593857, 2, 25177136391),
   (76555, true, 911645, 1, 867365100),
   (76570, true, 66087970, 27, 287626339000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints388

#print axioms CongruentPoints388.on_curve
#print axioms CongruentPoints388.indep
#print axioms CongruentPoints388.count
