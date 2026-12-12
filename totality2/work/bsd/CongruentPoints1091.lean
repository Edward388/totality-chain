/-
  bsd/CongruentPoints1091.lean — T39 goal G894: points for congruent curves in 217001–217200 with Tunnell A = 2B
  (n = 217029, 217063, 217095, 217102, 217118, 217121, 217141, 217146, 217151, 217153, 217182), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1091
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (217029, false, 207507, 1, 28962612),
   (217063, true, 19312447, 9, 35112842380),
   (217095, true, 32336020671529, 7849, 167412453872135754392),
   (217102, true, 267501012025, 246, 138185891285643955),
   (217118, true, 4675682, 1, 10099473120),
   (217121, true, 22379073617984161, 128800, 3304180955417191614888591),
   (217141, false, 108900, 1, 61993470),
   (217146, true, 229842, 1, 36115704),
   (217151, false, 1846724, 15, 66349080226),
   (217153, true, 4386633448672225, 4524, 290533887933481055648465),
   (217182, false, 216482, 1, 8106560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1091

#print axioms CongruentPoints1091.on_curve
#print axioms CongruentPoints1091.indep
#print axioms CongruentPoints1091.count
