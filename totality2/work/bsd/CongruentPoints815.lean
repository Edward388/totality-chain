/-
  bsd/CongruentPoints815.lean — T39 goal G857: points for congruent curves in 161801–162000 with Tunnell A = 2B
  (n = 161805, 161806, 161869, 161870, 161895, 161935, 161942, 161959, 161993, 161995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints815
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (161805, false, 186116, 3, 623088998),
   (161806, true, 1401106, 1, 1647369360),
   (161869, true, 24399559966852225, 384678, 725907575643421762387495),
   (161870, false, 1447220, 3, 200969900),
   (161895, false, 133948569, 77, 11000528989596),
   (161935, true, 27554699052049, 5841, 141704489952331965568),
   (161942, true, 629442, 1, 482572200),
   (161959, true, 890246569, 71, 10589921094600),
   (161993, true, 58749977, 19, 43162745340),
   (161995, true, 163805, 1, 9828300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints815

#print axioms CongruentPoints815.on_curve
#print axioms CongruentPoints815.indep
#print axioms CongruentPoints815.count
