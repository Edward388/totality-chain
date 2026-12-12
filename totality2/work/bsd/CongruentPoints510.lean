/-
  bsd/CongruentPoints510.lean — T39 goal G767: points for congruent curves in 100801–101000 with Tunnell A = 2B
  (n = 100807, 100826, 100830, 100833, 100873, 100878, 100911, 100955, 100965, 100966, 100997), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints510
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (100807, true, 1736500655109885025, 1100371, 2282637301159560640124323920),
   (100826, true, 263538, 1, 124996872),
   (100830, false, 36102270, 47, 1320600632400),
   (100833, false, 166868697, 79, 7838133809220),
   (100873, true, 115217914843146025, 1034448, 13677255176287121930940245),
   (100878, false, 75183350, 31, 530663221880),
   (100911, true, 917535720880960801, 1847554, 814605656849284310336808055),
   (100955, true, 61411653376, 705, 8774300228324624),
   (100965, true, 2930425536894025, 59268, 157467837157725987820475),
   (100966, true, 1213682, 1, 1332445224),
   (100997, true, 4010055625, 152, 206517463143675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints510

#print axioms CongruentPoints510.on_curve
#print axioms CongruentPoints510.indep
#print axioms CongruentPoints510.count
