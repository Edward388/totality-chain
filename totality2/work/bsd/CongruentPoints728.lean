/-
  bsd/CongruentPoints728.lean — T39 goal G844: points for congruent curves in 144401–144600 with Tunnell A = 2B
  (n = 144449, 144490, 144530, 144547, 144551, 144565, 144571, 144578, 144587, 144590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints728
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (144449, true, 75181888221001, 15345, 581355073025556035876),
   (144490, false, 4747210, 7, 11444565600),
   (144530, true, 2213444695225, 2964, 2697371989871259475),
   (144547, true, 12682819554900625, 40386, 1428067291981127514859025),
   (144551, true, 597529, 2, 116518155),
   (144565, true, 1650209036245225, 32802, 66737587078754648326675),
   (144571, false, 204687, 2, 244691937),
   (144578, true, 185150, 1, 49768320),
   (144587, false, 3905759, 60, 1028660922289),
   (144590, true, 579121, 2, 22585719)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints728

#print axioms CongruentPoints728.on_curve
#print axioms CongruentPoints728.indep
#print axioms CongruentPoints728.count
