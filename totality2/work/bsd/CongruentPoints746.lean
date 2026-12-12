/-
  bsd/CongruentPoints746.lean — T39 goal G846: points for congruent curves in 148001–148200 with Tunnell A = 2B
  (n = 148045, 148065, 148070, 148071, 148114, 148155, 148161, 148170, 148174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints746
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (148045, true, 176861811205, 949, 48869491265583000),
   (148065, false, 42689535, 17, 19221678000),
   (148070, true, 4543434025, 132, 252085137589675),
   (148071, true, 53409653913, 586, 3777527650217013),
   (148114, false, 1667741351, 210, 257905425863107),
   (148155, true, 151725, 1, 12744900),
   (148161, true, 58227273, 19, 175613455368),
   (148170, false, 772475, 3, 955376675),
   (148174, false, 89182539, 25, 235685846709)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints746

#print axioms CongruentPoints746.on_curve
#print axioms CongruentPoints746.indep
#print axioms CongruentPoints746.count
