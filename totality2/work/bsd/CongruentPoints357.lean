/-
  bsd/CongruentPoints357.lean — T39 goal G499: points for congruent curves in 70201–70400 with Tunnell A = 2B
  (n = 70205, 70215, 70231, 70233, 70273, 70295, 70310, 70330, 70345, 70363, 70367, 70370, 70374), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints357
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (70205, true, 890994405625, 1298, 833588113824061125),
   (70215, true, 3627775, 7, 2191176100),
   (70231, false, 103203072, 191, 26006941698192),
   (70233, false, 2440976, 35, 134364394268),
   (70273, false, 48223, 1, 11224920),
   (70295, true, 118744609, 27, 1167262840952),
   (70310, true, 8507510000, 29, 784681135953000),
   (70330, false, 2704, 1, 3654456),
   (70345, true, 89971255, 17, 831334396200),
   (70363, true, 203870273, 52, 1045698197985),
   (70367, true, 67304909628, 353, 17312228382885150),
   (70370, false, 17113519, 28, 216972311079),
   (70374, true, 22308558, 13, 89144997768)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints357

#print axioms CongruentPoints357.on_curve
#print axioms CongruentPoints357.indep
#print axioms CongruentPoints357.count
