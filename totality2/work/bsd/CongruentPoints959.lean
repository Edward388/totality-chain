/-
  bsd/CongruentPoints959.lean — T39 goal G881: points for congruent curves in 190601–190800 with Tunnell A = 2B
  (n = 190603, 190617, 190631, 190635, 190641, 190691, 190762, 190770, 190781, 190785, 190786, 190795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints959
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (190603, true, 584388988603, 293, 446562984951900180),
   (190617, false, 24346167, 182, 31154190840765),
   (190631, true, 420473, 1, 243019608),
   (190635, true, 1386240, 1, 1616634000),
   (190641, true, 111143703, 17, 1017631744668),
   (190691, true, 592169106975625, 55072, 3094769157123779621925),
   (190762, true, 9787558, 3, 30145678640),
   (190770, true, 356445, 1, 179764425),
   (190781, true, 14099283, 7, 39631492032),
   (190785, false, 2064615, 4, 3230732925),
   (190786, false, 1058, 1, 6205584),
   (190795, true, 194379583225, 622, 79279275146617275)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints959

#print axioms CongruentPoints959.on_curve
#print axioms CongruentPoints959.indep
#print axioms CongruentPoints959.count
