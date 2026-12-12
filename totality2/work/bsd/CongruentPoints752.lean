/-
  bsd/CongruentPoints752.lean — T39 goal G846: points for congruent curves in 149201–149400 with Tunnell A = 2B
  (n = 149215, 149226, 149245, 149270, 149357, 149362, 149370, 149395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints752
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (149215, false, 148225, 1, 6606600),
   (149226, true, 917301, 1, 866849445),
   (149245, true, 118048225, 22, 1014441309975),
   (149270, false, 94529655, 26, 343233860475),
   (149357, false, 61893, 1, 33816900),
   (149362, true, 58400542, 3, 446180140880),
   (149370, true, 34325226, 5, 199910116224),
   (149395, true, 167445, 1, 30945300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints752

#print axioms CongruentPoints752.on_curve
#print axioms CongruentPoints752.indep
#print axioms CongruentPoints752.count
