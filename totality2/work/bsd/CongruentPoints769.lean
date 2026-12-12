/-
  bsd/CongruentPoints769.lean — T39 goal G848: points for congruent curves in 152601–152800 with Tunnell A = 2B
  (n = 152609, 152670, 152691, 152698, 152706), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints769
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (152609, true, 485537, 1, 321178416),
   (152670, true, 613470, 1, 465379200),
   (152691, true, 201243, 1, 58806468),
   (152698, false, 17219475, 19, 217297621905),
   (152706, false, 40778702, 29, 777662618768)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints769

#print axioms CongruentPoints769.on_curve
#print axioms CongruentPoints769.indep
#print axioms CongruentPoints769.count
