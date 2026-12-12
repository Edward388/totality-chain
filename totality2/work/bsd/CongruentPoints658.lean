/-
  bsd/CongruentPoints658.lean — T39 goal G836: points for congruent curves in 130401–130600 with Tunnell A = 2B
  (n = 130402, 130409, 130414, 130435, 130462, 130465, 130474, 130494, 130515, 130526, 130594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints658
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (130402, true, 7966427722598515921, 7473020, 9115419545005269949144111719),
   (130409, true, 732967283767957225, 768128, 624051809523219872612493195),
   (130414, false, 1861875, 17, 51364935825),
   (130435, true, 12312475, 9, 22184785700),
   (130462, true, 110408121, 10, 1151988713331),
   (130465, true, 17572200385, 171, 2273816874265300),
   (130474, true, 887486464225, 316, 835979839233326895),
   (130494, false, 4677012032, 251, 462393236510128),
   (130515, false, 539, 9, 245436884),
   (130526, true, 12204181, 9, 21296295845),
   (130594, true, 10923138, 7, 29257594752)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints658

#print axioms CongruentPoints658.on_curve
#print axioms CongruentPoints658.indep
#print axioms CongruentPoints658.count
