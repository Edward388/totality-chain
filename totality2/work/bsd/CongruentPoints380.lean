/-
  bsd/CongruentPoints380.lean — T39 goal G570: points for congruent curves in 74801–75000 with Tunnell A = 2B
  (n = 74802, 74806, 74810, 74814, 74822, 74855, 74881, 74890, 74919, 74930, 74953, 74965, 74969, 74971, 74985, 74989, 74994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints380
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (74802, false, 25886, 5, 300845888),
   (74806, true, 50574393, 26, 5321953203),
   (74810, true, 171610, 1, 63980400),
   (74814, false, 61347, 1, 10606167),
   (74822, true, 54712438, 27, 31614560560),
   (74855, true, 3201862225, 202, 54352937621775),
   (74881, false, 2876099967, 196, 2957149881153),
   (74890, false, 90000, 13, 3796827000),
   (74919, true, 292230924375, 1867, 70902165364208100),
   (74930, true, 80645, 1, 8467725),
   (74953, true, 18222395403064609, 86005, 2458708805812828388838648),
   (74965, true, 7751381, 1, 21579844704),
   (74969, false, 21904, 5, 277366356),
   (74971, true, 102280354969, 990, 22754186437415797),
   (74985, true, 30006900625, 191, 5176300896149500),
   (74989, true, 151930625, 16, 1857689531775),
   (74994, true, 126150, 1, 36028440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints380

#print axioms CongruentPoints380.on_curve
#print axioms CongruentPoints380.indep
#print axioms CongruentPoints380.count
