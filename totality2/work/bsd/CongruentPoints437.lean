/-
  bsd/CongruentPoints437.lean — T39 goal G661: points for congruent curves in 86201–86400 with Tunnell A = 2B
  (n = 86205, 86270, 86281, 86295, 86305, 86315, 86335, 86339, 86366, 86370, 86385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints437
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (86205, true, 29182133841, 250, 4899418485059889),
   (86270, false, 456020, 3, 424355300),
   (86281, true, 256144906849, 1086, 118967828795822825),
   (86295, false, 3330750081, 769, 2938883141385828),
   (86305, true, 3553225, 2, 6666142275),
   (86315, true, 25018697929, 90, 3955737021601283),
   (86335, true, 970225, 3, 572304700),
   (86339, false, 533292623, 96, 13637423117591),
   (86366, true, 9721600, 1, 30310247520),
   (86370, true, 360150, 1, 209827800),
   (86385, false, 1115465, 11, 10976516200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints437

#print axioms CongruentPoints437.on_curve
#print axioms CongruentPoints437.indep
#print axioms CongruentPoints437.count
