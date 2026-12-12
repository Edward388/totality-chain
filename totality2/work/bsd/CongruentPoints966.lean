/-
  bsd/CongruentPoints966.lean — T39 goal G882: points for congruent curves in 192001–192200 with Tunnell A = 2B
  (n = 192005, 192010, 192014, 192037, 192038, 192045, 192065, 192090, 192146), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints966
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (192005, true, 967242655275625, 28538, 29686034874193025182125),
   (192010, true, 4791150, 1, 10478777400),
   (192014, false, 19200439, 10, 841769691),
   (192037, true, 816373842756787225, 1957722, 319124667050115466668845365),
   (192038, false, 380023, 2, 411525765),
   (192045, true, 2441901, 1, 3804037776),
   (192065, true, 2640625, 3, 3243857500),
   (192090, true, 681414, 1, 539679888),
   (192146, true, 240818, 1, 71237712)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints966

#print axioms CongruentPoints966.on_curve
#print axioms CongruentPoints966.indep
#print axioms CongruentPoints966.count
