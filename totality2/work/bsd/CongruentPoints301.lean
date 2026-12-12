/-
  bsd/CongruentPoints301.lean — T39 goal G375: points for congruent curves in 59001–59200 with Tunnell A = 2B
  (n = 59010, 59015, 59037, 59039, 59070, 59074, 59109, 59126, 59185, 59187, 59189, 59195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints301
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (59010, true, 59290, 1, 1401400),
   (59015, true, 1151329, 3, 1096065208),
   (59037, false, 496947, 13, 7024681620),
   (59039, true, 1371636826561, 2926, 1493365293478064775),
   (59070, true, 340605, 1, 195769575),
   (59074, true, 515923660886209, 47422, 11323504595430581276415),
   (59109, true, 137275, 1, 45904760),
   (59126, false, 83513783, 42, 570966192091),
   (59185, false, 11027456, 15, 24789815072),
   (59187, true, 4302677881, 250, 144145209438971),
   (59189, false, 12100, 1, 6373290),
   (59195, true, 257645, 1, 127278900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints301

#print axioms CongruentPoints301.on_curve
#print axioms CongruentPoints301.indep
#print axioms CongruentPoints301.count
