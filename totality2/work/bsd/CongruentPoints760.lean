/-
  bsd/CongruentPoints760.lean — T39 goal G847: points for congruent curves in 150801–151000 with Tunnell A = 2B
  (n = 150805, 150807, 150815, 150823, 150838, 150854, 150866, 150870, 150897, 150909, 150955, 150971, 150974, 150990, 150994, 150997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints760
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (150805, false, 67600, 1, 35049300),
   (150807, false, 65025, 1, 34697340),
   (150815, true, 151900, 1, 7063350),
   (150823, true, 12482475625, 217, 1146868487879400),
   (150838, true, 107321237, 7, 1109164984395),
   (150854, false, 1514051, 5, 4250145207),
   (150866, true, 18179353, 6, 73971787357),
   (150870, true, 17727225, 8, 62594831475),
   (150897, true, 81031689, 5, 728636947488),
   (150909, true, 154275, 1, 12588840),
   (150955, false, 651605, 3, 962317700),
   (150971, true, 620991099214249, 63566, 2896143644419212390285),
   (150974, false, 20752598, 13, 67618872456),
   (150990, true, 1566726, 1, 1951925976),
   (150994, true, 767783426337, 424, 672336205303658289),
   (150997, true, 4638172, 1, 9983665230)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints760

#print axioms CongruentPoints760.on_curve
#print axioms CongruentPoints760.indep
#print axioms CongruentPoints760.count
