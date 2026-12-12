/-
  bsd/CongruentPoints961.lean — T39 goal G881: points for congruent curves in 191001–191200 with Tunnell A = 2B
  (n = 191022, 191039, 191101, 191105, 191114, 191121, 191130, 191177, 191190, 191193), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints961
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (191022, true, 3610477, 3, 6032682305),
   (191039, true, 1323072762001, 1271, 1479883749490757520),
   (191101, false, 17051, 1, 24854340),
   (191105, true, 53802194209, 427, 9508864822697652),
   (191114, false, 379456, 5, 2933858928),
   (191121, true, 502768, 1, 329731388),
   (191130, true, 349830, 1, 173300400),
   (191177, false, 3356877824, 195, 373589586548576),
   (191190, false, 2145629775, 1294, 14828641474458825),
   (191193, true, 482571132, 1, 10600881342210)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints961

#print axioms CongruentPoints961.on_curve
#print axioms CongruentPoints961.indep
#print axioms CongruentPoints961.count
