/-
  bsd/CongruentPoints1068.lean — T39 goal G892: points for congruent curves in 212401–212600 with Tunnell A = 2B
  (n = 212421, 212439, 212478, 212506, 212509, 212565, 212574, 212583), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1068
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (212421, false, 180708, 1, 47465154),
   (212439, false, 212097, 1, 5549292),
   (212478, false, 94178, 1, 58451120),
   (212506, true, 320006, 1, 135346800),
   (212509, false, 206459, 1, 22876260),
   (212565, false, 6129975, 8, 30069092475),
   (212574, false, 938975, 16, 52724499535),
   (212583, true, 255367, 1, 71502760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1068

#print axioms CongruentPoints1068.on_curve
#print axioms CongruentPoints1068.indep
#print axioms CongruentPoints1068.count
