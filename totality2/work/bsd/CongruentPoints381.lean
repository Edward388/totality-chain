/-
  bsd/CongruentPoints381.lean — T39 goal G573: points for congruent curves in 75001–75200 with Tunnell A = 2B
  (n = 75003, 75009, 75010, 75026, 75030, 75047, 75065, 75095, 75130, 75174, 75198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints381
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (75003, true, 84525, 1, 11331180),
   (75009, true, 1467754057081, 165, 1778195528840172104),
   (75010, true, 21640385, 16, 46418625825),
   (75026, true, 947968, 3, 647817632),
   (75030, true, 75645, 1, 2647575),
   (75047, true, 208474375, 17, 2993753059200),
   (75065, true, 168642559200025, 22568, 2133013954938281257725),
   (75095, true, 4314730759249, 1695, 8951316978147629932),
   (75130, false, 660275, 3, 118431775),
   (75174, false, 98, 1, 744184),
   (75198, true, 124002, 1, 34720560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints381

#print axioms CongruentPoints381.on_curve
#print axioms CongruentPoints381.indep
#print axioms CongruentPoints381.count
