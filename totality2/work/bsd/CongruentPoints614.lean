/-
  bsd/CongruentPoints614.lean — T39 goal G815: points for congruent curves in 121601–121800 with Tunnell A = 2B
  (n = 121638, 121659, 121666, 121673, 121691, 121695, 121713, 121730, 121737, 121791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints614
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (121638, true, 3425004, 5, 2916372492),
   (121659, false, 2677314624, 367, 836469926911080),
   (121666, false, 15646527, 16, 106528286943),
   (121673, true, 133225, 1, 19806360),
   (121691, true, 239419633, 24, 3542265558217),
   (121695, true, 4432320, 1, 9327879000),
   (121713, false, 43888310199, 2905, 214984353600464076),
   (121730, true, 211688470, 23, 2934002194200),
   (121737, false, 6201872, 13, 48852114940),
   (121791, true, 2256271363921, 3038, 2938587642970528625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints614

#print axioms CongruentPoints614.on_curve
#print axioms CongruentPoints614.indep
#print axioms CongruentPoints614.count
