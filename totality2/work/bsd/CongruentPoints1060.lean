/-
  bsd/CongruentPoints1060.lean — T39 goal G891: points for congruent curves in 210801–211000 with Tunnell A = 2B
  (n = 210833, 210858, 210865, 210910, 210917, 210921, 210958, 210991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1060
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (210833, true, 522808225, 41, 8788069826640),
   (210858, false, 293223551, 100, 35756015913793),
   (210865, false, 112896, 1, 59840592),
   (210910, false, 3719744, 9, 32158214704),
   (210917, true, 453125, 1, 269961000),
   (210921, true, 28086547870233889, 115430, 4683413741028290173176713),
   (210958, false, 12711875, 9, 40713084775),
   (210991, false, 184041, 1, 44264220)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1060

#print axioms CongruentPoints1060.on_curve
#print axioms CongruentPoints1060.indep
#print axioms CongruentPoints1060.count
