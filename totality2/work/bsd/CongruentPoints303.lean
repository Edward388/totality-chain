/-
  bsd/CongruentPoints303.lean — T39 goal G377: points for congruent curves in 59401–59600 with Tunnell A = 2B
  (n = 59415, 59430, 59449, 59451, 59455, 59469, 59478, 59495, 59498, 59501, 59558, 59561, 59577, 59595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints303
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (59415, true, 1357225, 2, 1556737075),
   (59430, true, 10091214, 13, 3108093912),
   (59449, true, 2157961, 6, 406288675),
   (59451, true, 320572, 1, 178356374),
   (59455, true, 7900255, 1, 22204927800),
   (59469, false, 1436053263, 314, 215428244988321),
   (59478, true, 476928, 1, 326795040),
   (59495, true, 1540081, 5, 495724896),
   (59498, false, 68231, 30, 13987348397),
   (59501, true, 89557, 1, 20030556),
   (59558, true, 228098146742, 499, 108708322521469680),
   (59561, true, 28099848263041, 16587, 121004071756118624600),
   (59577, false, 11025, 1, 6147540),
   (59595, true, 2721505, 6, 2762327575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints303

#print axioms CongruentPoints303.on_curve
#print axioms CongruentPoints303.indep
#print axioms CongruentPoints303.count
