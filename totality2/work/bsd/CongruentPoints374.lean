/-
  bsd/CongruentPoints374.lean — T39 goal G551: points for congruent curves in 73601–73800 with Tunnell A = 2B
  (n = 73606, 73630, 73690, 73705, 73723, 73730, 73734, 73749, 73766, 73770), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints374
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (73606, false, 12849434, 15, 37453669136),
   (73630, true, 2930474, 5, 3903391368),
   (73690, false, 44890, 1, 12381600),
   (73705, false, 12100, 1, 7997550),
   (73723, true, 3553225, 6, 4453367165),
   (73730, false, 767376, 13, 10894564968),
   (73734, false, 32400, 1, 11922120),
   (73749, true, 141267, 1, 45286164),
   (73766, true, 207351837, 53, 110925904089),
   (73770, false, 17035350, 31, 284029531200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints374

#print axioms CongruentPoints374.on_curve
#print axioms CongruentPoints374.indep
#print axioms CongruentPoints374.count
