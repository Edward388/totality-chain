/-
  bsd/CongruentPoints1092.lean — T39 goal G894: points for congruent curves in 217201–217400 with Tunnell A = 2B
  (n = 217211, 217295, 217301, 217321, 217331, 217355, 217371), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1092
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (217211, false, 8659307, 7, 18210603048),
   (217295, true, 70680423337225, 4011, 593494710054456415400),
   (217301, false, 3128430479, 120, 3712170332681),
   (217321, false, 133225, 1, 62669040),
   (217331, true, 709639830419, 749, 588912265907616300),
   (217355, true, 518245225, 48, 3036511004725),
   (217371, false, 216293, 1, 10055584)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1092

#print axioms CongruentPoints1092.on_curve
#print axioms CongruentPoints1092.indep
#print axioms CongruentPoints1092.count
