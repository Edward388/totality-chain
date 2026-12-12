/-
  bsd/CongruentPoints950.lean — T39 goal G880: points for congruent curves in 188801–189000 with Tunnell A = 2B
  (n = 188810, 188841, 188845, 188849, 188870, 188885, 188914, 188935, 188963, 188970, 188989), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints950
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (188810, true, 382400, 1, 205635600),
   (188841, false, 51984, 1, 41392260),
   (188845, true, 1050625, 2, 748470375),
   (188849, true, 9327007, 7, 3566702544),
   (188870, true, 68743125, 19, 72670648875),
   (188885, false, 174724, 1, 29994426),
   (188914, false, 83283422, 27, 1000957795712),
   (188935, true, 11906398819225, 6721, 28646741391119821800),
   (188963, true, 417219229143025, 30704, 7706220972781254070455),
   (188970, false, 1470, 1, 7245000),
   (188989, false, 125732, 1, 50031102)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints950

#print axioms CongruentPoints950.on_curve
#print axioms CongruentPoints950.indep
#print axioms CongruentPoints950.count
