/-
  bsd/CongruentPoints369.lean — T39 goal G536: points for congruent curves in 72601–72800 with Tunnell A = 2B
  (n = 72610, 72611, 72649, 72651, 72663, 72674, 72709, 72745, 72779, 72789, 72790, 72794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints369
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (72610, true, 4973785, 8, 3954159075),
   (72611, true, 78038172, 19, 649329743586),
   (72649, true, 70516271401, 607, 17323990341415800),
   (72651, false, 5905227, 43, 326119498812),
   (72663, true, 1473813982381225, 16709, 56574778414089515378140),
   (72674, true, 1858378, 3, 2371290328),
   (72709, false, 24037, 1, 10638888),
   (72745, true, 8858100229785361, 70310, 833014768823057732910609),
   (72779, true, 147985626721, 874, 52758575760938025),
   (72789, false, 20827971, 385, 49239074903292),
   (72790, false, 2575684190, 1641, 9947127630208600),
   (72794, true, 20285596459365169, 527774, 86830413406868288560905)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints369

#print axioms CongruentPoints369.on_curve
#print axioms CongruentPoints369.indep
#print axioms CongruentPoints369.count
