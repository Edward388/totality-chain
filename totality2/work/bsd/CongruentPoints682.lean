/-
  bsd/CongruentPoints682.lean — T39 goal G839: points for congruent curves in 135201–135400 with Tunnell A = 2B
  (n = 135206, 135226, 135235, 135265, 135285, 135309, 135311, 135326, 135327, 135343, 135394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints682
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (135206, false, 2585664, 5, 3500773584),
   (135226, false, 26, 1, 689520),
   (135235, true, 437019025, 52, 5002680536775),
   (135265, true, 744185, 2, 440773125),
   (135285, false, 18792725, 13, 56448676900),
   (135309, true, 252333, 1, 106989192),
   (135311, false, 108900, 1, 26502630),
   (135326, true, 1816418, 1, 2441265792),
   (135327, false, 7838775, 806, 246137981959485),
   (135343, true, 61567577943001, 20925, 131000575369757288624),
   (135394, true, 34457773, 13, 151235165697)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints682

#print axioms CongruentPoints682.on_curve
#print axioms CongruentPoints682.indep
#print axioms CongruentPoints682.count
