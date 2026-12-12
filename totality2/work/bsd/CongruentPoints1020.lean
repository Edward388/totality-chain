/-
  bsd/CongruentPoints1020.lean — T39 goal G887: points for congruent curves in 202801–203000 with Tunnell A = 2B
  (n = 202831, 202839, 202865, 202935, 202946), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1020
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (202831, true, 811801, 2, 25070325),
   (202839, false, 8578479, 8, 28537526745),
   (202865, true, 211185, 1, 26972400),
   (202935, true, 29863815, 7, 153886482000),
   (202946, true, 110037634, 15, 1050203582848)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1020

#print axioms CongruentPoints1020.on_curve
#print axioms CongruentPoints1020.indep
#print axioms CongruentPoints1020.count
