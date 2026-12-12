/-
  bsd/CongruentPoints1202.lean — T39 goal G905: points for congruent curves in 239201–239400 with Tunnell A = 2B
  (n = 239234, 239246, 239279, 239286, 239295, 239323, 239326, 239330, 239371), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1202
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (239234, false, 156816, 1, 71545320),
   (239246, false, 11775463, 22, 395295401949),
   (239279, false, 1391743, 4, 4207520961),
   (239286, true, 2530914, 1, 4008356280),
   (239295, false, 26880, 1, 38984400),
   (239323, false, 429779, 15, 35300082356),
   (239326, true, 24191219260849, 3874, 117664690193692234185),
   (239330, false, 178766, 27, 73767812048),
   (239371, true, 86675708, 17, 486178151718)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1202

#print axioms CongruentPoints1202.on_curve
#print axioms CongruentPoints1202.indep
#print axioms CongruentPoints1202.count
