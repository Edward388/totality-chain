/-
  bsd/CongruentPoints533.lean — T39 goal G779: points for congruent curves in 105401–105600 with Tunnell A = 2B
  (n = 105414, 105427, 105438, 105481, 105493, 105521, 105549, 105567), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints533
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (105414, true, 169362, 1, 54552024),
   (105427, true, 2896439783449, 2490, 4802262788164197707),
   (105438, false, 3174, 25, 3712621176),
   (105481, true, 5823063481, 151, 404680200844920),
   (105493, true, 24542668921, 460, 1598070297156531),
   (105521, false, 74529, 5, 719893356),
   (105549, true, 430323273, 62, 2974537904067),
   (105567, false, 567, 1, 2513700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints533

#print axioms CongruentPoints533.on_curve
#print axioms CongruentPoints533.indep
#print axioms CongruentPoints533.count
