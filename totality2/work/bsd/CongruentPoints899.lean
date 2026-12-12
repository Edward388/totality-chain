/-
  bsd/CongruentPoints899.lean — T39 goal G875: points for congruent curves in 178601–178800 with Tunnell A = 2B
  (n = 178611, 178665, 178689, 178710, 178789), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints899
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (178611, false, 21992822037, 2137, 120920464110415788),
   (178665, true, 234135, 1, 73220400),
   (178689, false, 668367, 2, 207083457),
   (178710, true, 287490, 1, 120745800),
   (178789, false, 24336, 1, 27631500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints899

#print axioms CongruentPoints899.on_curve
#print axioms CongruentPoints899.indep
#print axioms CongruentPoints899.count
