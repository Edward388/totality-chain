/-
  bsd/CongruentPoints80.lean — T39 goal G134: points for congruent curves in 14801–15000 with Tunnell A = 2B
  (n = 14807, 14818, 14835, 14838, 14861, 14890, 14893, 14910, 14911, 14915, 14929, 14934, 14938, 14946, 14959, 14965, 14978, 14989, 14991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints80
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (14807, true, 1221025, 9, 252996380),
   (14818, true, 310000, 1, 172403400),
   (14835, true, 31740, 1, 4999050),
   (14838, true, 475212, 1, 327430620),
   (14861, false, 155407, 4, 70943817),
   (14890, true, 22090, 1, 2425200),
   (14893, true, 2976957, 7, 4979682840),
   (14910, true, 69360, 1, 17839800),
   (14911, true, 231361, 1, 111053280),
   (14915, true, 468331, 1, 320338404),
   (14929, true, 118116629761, 697, 40517843515924320),
   (14934, true, 19266, 1, 1689480),
   (14938, true, 81862, 1, 23028720),
   (14946, true, 16854, 1, 1011240),
   (14959, true, 143256961, 89, 963680683680),
   (14965, true, 284089, 4, 81489837),
   (14978, true, 27246656547889, 38280, 84273961515006611287),
   (14989, true, 38593477, 23, 234641978844),
   (14991, false, 2911332, 47, 56284304922)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints80

#print axioms CongruentPoints80.on_curve
#print axioms CongruentPoints80.indep
#print axioms CongruentPoints80.count
