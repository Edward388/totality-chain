/-
  bsd/CongruentPoints666.lean — T39 goal G837: points for congruent curves in 132001–132200 with Tunnell A = 2B
  (n = 132009, 132015, 132017, 132046, 132107, 132117, 132146, 132186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints666
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (132009, false, 2752281, 5, 3021218172),
   (132015, true, 25130175625, 311, 3431207612019500),
   (132017, true, 5036833115521, 3255, 10859497526941938944),
   (132046, true, 7395858, 7, 9742810272),
   (132107, true, 1026882025, 16, 32888583631605),
   (132117, true, 328683, 1, 172543680),
   (132146, true, 828352, 1, 744259824),
   (132186, true, 4869228, 1, 10740637908)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints666

#print axioms CongruentPoints666.on_curve
#print axioms CongruentPoints666.indep
#print axioms CongruentPoints666.count
