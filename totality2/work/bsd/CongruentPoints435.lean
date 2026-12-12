/-
  bsd/CongruentPoints435.lean — T39 goal G658: points for congruent curves in 85801–86000 with Tunnell A = 2B
  (n = 85839, 85873, 85899, 85930, 85962, 85971, 85974, 85990, 85994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints435
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (85839, true, 3145584, 5, 4079036052),
   (85873, true, 712975, 1, 597638160),
   (85899, true, 112651, 1, 24461360),
   (85930, true, 187850, 1, 72399600),
   (85962, true, 576738, 1, 433101240),
   (85971, true, 501843, 1, 350254512),
   (85974, true, 26780901, 1, 138591162675),
   (85990, true, 894010, 1, 841386000),
   (85994, true, 98838, 1, 15317952)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints435

#print axioms CongruentPoints435.on_curve
#print axioms CongruentPoints435.indep
#print axioms CongruentPoints435.count
