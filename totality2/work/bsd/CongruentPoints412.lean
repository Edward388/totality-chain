/-
  bsd/CongruentPoints412.lean — T39 goal G627: points for congruent curves in 81201–81400 with Tunnell A = 2B
  (n = 81205, 81206, 81237, 81247, 81265, 81282, 81294, 81311, 81322, 81361, 81367, 81374), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints412
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (81205, false, 48400, 1, 14345100),
   (81206, true, 1806801053929, 4704, 253965981251139445),
   (81237, true, 15983280625, 362, 1507249029867425),
   (81247, true, 77887914620569, 27675, 413408309462048483128),
   (81265, true, 123950480223025, 38796, 223477163403448901975),
   (81282, true, 180918, 1, 68748840),
   (81294, true, 64791318, 11, 515479726008),
   (81311, true, 11785489, 7, 38077462800),
   (81322, true, 30823069225, 402, 4894928740965835),
   (81361, true, 1086652, 1, 1129574754),
   (81367, true, 12962782322915006569, 593275, 46670911445248865686717043628),
   (81374, true, 3162362, 1, 5621776104)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints412

#print axioms CongruentPoints412.on_curve
#print axioms CongruentPoints412.indep
#print axioms CongruentPoints412.count
