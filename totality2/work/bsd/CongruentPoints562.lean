/-
  bsd/CongruentPoints562.lean — T39 goal G782: points for congruent curves in 111201–111400 with Tunnell A = 2B
  (n = 111201, 111221, 111233, 111274, 111287, 111361, 111373, 111386, 111390, 111395, 111397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints562
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (111201, false, 2509143, 38, 254322956979),
   (111221, true, 22525371, 7, 103731301080),
   (111233, true, 583107173335557025, 447848, 444943098516541275831202545),
   (111274, true, 1105150, 3, 491314040),
   (111287, true, 132007975, 21, 1407987743140),
   (111361, true, 363637172748529, 56615, 1324633347441687573792),
   (111373, true, 6519823658430625, 207126, 358190383710743426531575),
   (111386, true, 151558, 1, 40011312),
   (111390, true, 586654, 1, 441163808),
   (111395, true, 19467225625, 418, 53986131292875),
   (111397, true, 11056869416265765625, 127966, 36766159325416988118612562875)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints562

#print axioms CongruentPoints562.on_curve
#print axioms CongruentPoints562.indep
#print axioms CongruentPoints562.count
