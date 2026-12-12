/-
  bsd/CongruentPoints1059.lean — T39 goal G891: points for congruent curves in 210601–210800 with Tunnell A = 2B
  (n = 210606, 210630, 210641, 210658, 210678, 210693, 210710, 210714, 210795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1059
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (210606, false, 65919942, 19, 307556172792),
   (210630, true, 2190909, 1, 3227900823),
   (210641, true, 7324411513225, 5257, 12030285586440598380),
   (210658, false, 13065171374, 525, 6466526966608624),
   (210678, false, 3, 1, 364905),
   (210693, true, 466725, 1, 284515560),
   (210710, false, 85291, 17, 17784193173),
   (210714, true, 8799126, 5, 20906723376),
   (210795, true, 1378416, 1, 1599307164)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1059

#print axioms CongruentPoints1059.on_curve
#print axioms CongruentPoints1059.indep
#print axioms CongruentPoints1059.count
