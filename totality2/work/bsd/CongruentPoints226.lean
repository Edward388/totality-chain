/-
  bsd/CongruentPoints226.lean — T39 goal G295: points for congruent curves in 44001–44200 with Tunnell A = 2B
  (n = 44015, 44022, 44031, 44105, 44110, 44115, 44135, 44166, 44183, 44187), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints226
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (44015, true, 199515625, 39, 2654771432500),
   (44022, false, 9061008, 19, 39299701320),
   (44031, false, 4356, 1, 2891790),
   (44105, true, 4519284991321, 6258, 8877981615999300181),
   (44110, false, 13690, 1, 4906200),
   (44115, true, 748225, 4, 214740575),
   (44135, true, 611585, 1, 477036300),
   (44166, true, 187489, 2, 27185905),
   (44183, true, 15405625, 7, 59867020200),
   (44187, false, 11892243, 19, 36662274000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints226

#print axioms CongruentPoints226.on_curve
#print axioms CongruentPoints226.indep
#print axioms CongruentPoints226.count
