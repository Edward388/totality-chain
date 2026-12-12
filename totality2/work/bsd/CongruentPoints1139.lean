/-
  bsd/CongruentPoints1139.lean — T39 goal G899: points for congruent curves in 226601–226800 with Tunnell A = 2B
  (n = 226609, 226614, 226626, 226655, 226706, 226722, 226734, 226751, 226765), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1139
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (226609, true, 963818910157489, 64961, 3736565794108357229280),
   (226614, true, 23261766, 5, 108814311936),
   (226626, true, 36373473, 4, 218277211473),
   (226655, true, 1243566213409, 955, 1367473082076766548),
   (226706, true, 12270528, 7, 18257295888),
   (226722, true, 10186854, 5, 27015536808),
   (226734, true, 282534, 1, 89603640),
   (226751, true, 5950853244, 41, 458116702568910),
   (226765, true, 264275, 1, 69768600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1139

#print axioms CongruentPoints1139.on_curve
#print axioms CongruentPoints1139.indep
#print axioms CongruentPoints1139.count
