/-
  bsd/CongruentPoints61.lean — T39 goal G115: points for congruent curves in 11401–11600 with Tunnell A = 2B
  (n = 11401, 11406, 11431, 11445, 11446, 11453, 11455, 11458, 11477, 11487, 11513, 11523, 11526, 11534, 11535, 11539, 11571, 11577, 11590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints61
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (11401, false, 76176, 5, 75805332),
   (11406, false, 6, 5, 698472),
   (11431, true, 29681408, 49, 61568515632),
   (11445, true, 2007889, 6, 2784633137),
   (11446, false, 94178, 3, 12809944),
   (11453, true, 4179905025274225, 494158, 200837344085251772597985),
   (11455, true, 18567351730225, 7598, 79955680265579964225),
   (11458, true, 1781843210449, 9230, 1989839519658339207),
   (11477, false, 136367, 48, 9764718425),
   (11487, true, 8377852, 27, 733062050),
   (11513, true, 3940225, 18, 2519379865),
   (11523, true, 18723, 1, 2019240),
   (11526, false, 1922, 1, 498232),
   (11534, false, 898704, 37, 14944698600),
   (11535, true, 8870415, 17, 24482345400),
   (11539, true, 109008153845809, 64220, 1023936022005467448873),
   (11571, true, 409948, 3, 253867922),
   (11577, true, 485809, 5, 271958248),
   (11590, false, 127397890, 673, 59233412001000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints61

#print axioms CongruentPoints61.on_curve
#print axioms CongruentPoints61.indep
#print axioms CongruentPoints61.count
