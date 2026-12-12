/-
  bsd/CongruentPoints998.lean — T39 goal G885: points for congruent curves in 198401–198600 with Tunnell A = 2B
  (n = 198402, 198434, 198455, 198470, 198471, 198493, 198510, 198527, 198541, 198569, 198582, 198591, 198593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints998
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (198402, false, 318454818, 47, 5373396206640),
   (198434, true, 548208, 1, 378375192),
   (198455, true, 5571855870868225, 24998, 415807398020909211368025),
   (198470, true, 16645167862801, 3124, 67448414055023844999),
   (198471, true, 144288417, 1, 1733192465004),
   (198493, false, 18452772, 11, 66039237810),
   (198510, false, 17339459115, 373, 2830722561886725),
   (198527, true, 103390144, 15, 948102713272),
   (198541, true, 24905475, 11, 32784460380),
   (198569, true, 2229049, 2, 3109523355),
   (198582, true, 285759498, 17, 4732177286880),
   (198591, false, 27225, 1, 32458140),
   (198593, false, 50625, 1, 43207200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints998

#print axioms CongruentPoints998.on_curve
#print axioms CongruentPoints998.indep
#print axioms CongruentPoints998.count
