/-
  bsd/CongruentPoints954.lean — T39 goal G880: points for congruent curves in 189601–189800 with Tunnell A = 2B
  (n = 189635, 189654, 189695, 189698, 189721, 189735, 189761), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints954
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (189635, true, 3910000, 3, 6956085500),
   (189654, false, 176400, 1, 29254680),
   (189695, true, 7780557103225, 2242, 21539222909734899525),
   (189698, false, 74498, 1, 47616960),
   (189721, true, 436517449, 41, 6227266457880),
   (189735, false, 17246775, 137, 14788953433800),
   (189761, true, 464607, 1, 289067064)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints954

#print axioms CongruentPoints954.on_curve
#print axioms CongruentPoints954.indep
#print axioms CongruentPoints954.count
