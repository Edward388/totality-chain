/-
  bsd/CongruentPoints91.lean — T39 goal G145: points for congruent curves in 17001–17200 with Tunnell A = 2B
  (n = 17009, 17015, 17017, 17030, 17059, 17067, 17085, 17094, 17095, 17113, 17114, 17119, 17121, 17135, 17141), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints91
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (17009, false, 6400, 1, 1260720),
   (17015, true, 50225, 1, 10590300),
   (17017, false, 592900, 37, 17932319790),
   (17030, false, 35016930, 73, 495444354600),
   (17059, false, 1757007, 88, 175092379287),
   (17067, false, 3600, 1, 1000980),
   (17085, true, 17340, 1, 390150),
   (17094, true, 804972, 1, 722059884),
   (17095, true, 79818732461689, 20581, 710170693179127584612),
   (17113, true, 4971685873, 89, 350424159490020),
   (17114, true, 20812, 1, 1708476),
   (17119, true, 47753, 1, 9741612),
   (17121, true, 7516119, 19, 11725145640),
   (17135, true, 479009331025, 4847, 179675226520397400),
   (17141, false, 12100, 1, 1335510)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints91

#print axioms CongruentPoints91.on_curve
#print axioms CongruentPoints91.indep
#print axioms CongruentPoints91.count
