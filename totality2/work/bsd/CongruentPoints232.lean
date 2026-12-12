/-
  bsd/CongruentPoints232.lean — T39 goal G302: points for congruent curves in 45201–45400 with Tunnell A = 2B
  (n = 45201, 45211, 45241, 45271, 45283, 45313, 45318, 45339, 45349, 45365, 45366, 45370, 45381, 45390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints232
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (45201, true, 19092207, 13, 76454181396),
   (45211, true, 381919589, 49, 7155937568520),
   (45241, true, 52441, 1, 6073080),
   (45271, true, 3892729, 7, 6311311320),
   (45283, false, 44100, 1, 2159430),
   (45313, false, 147112553, 963, 509680003598360),
   (45318, true, 1374646, 5, 912764944),
   (45339, false, 1096772, 1059, 53250297015322),
   (45349, false, 652864, 5, 748916616),
   (45365, true, 65933491, 37, 179785414536),
   (45366, false, 254016, 5, 557090352),
   (45370, true, 28501434, 1, 152159655648),
   (45381, false, 43923, 1, 2391444),
   (45390, true, 46546, 1, 2224144)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints232

#print axioms CongruentPoints232.on_curve
#print axioms CongruentPoints232.indep
#print axioms CongruentPoints232.count
