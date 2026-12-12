/-
  bsd/CongruentPoints126.lean — T39 goal G185: points for congruent curves in 24001–24200 with Tunnell A = 2B
  (n = 24045, 24054, 24070, 24081, 24094, 24095, 24133, 24135, 24161, 24190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints126
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (24045, false, 7442100624, 571, 212634209412324),
   (24054, false, 1387778, 11, 3013867304),
   (24070, true, 6759939150, 293, 529190740930200),
   (24081, true, 60809148, 11, 473646380562),
   (24094, true, 1468898, 1, 1780036992),
   (24095, true, 105625, 2, 14044875),
   (24133, true, 2460647136025, 9954, 910884741748650955),
   (24135, true, 2588881, 4, 4118909671),
   (24161, true, 224090271426025, 18031, 3352490227184911215060),
   (24190, false, 9610, 1, 2176200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints126

#print axioms CongruentPoints126.on_curve
#print axioms CongruentPoints126.indep
#print axioms CongruentPoints126.count
