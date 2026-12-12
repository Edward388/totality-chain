/-
  bsd/CongruentPoints1017.lean — T39 goal G887: points for congruent curves in 202201–202400 with Tunnell A = 2B
  (n = 202215, 202279, 202286, 202290, 202386, 202389, 202395, 202398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1017
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (202215, true, 293134099440, 983, 118306060581044700),
   (202279, false, 25885503, 16, 228183589599),
   (202286, false, 1039682, 3, 1523870992),
   (202290, true, 204490, 1, 13527800),
   (202386, true, 7335202, 3, 19244101184),
   (202389, false, 26861135543, 778, 19588839526250819),
   (202395, true, 132568725, 13, 1474694496900),
   (202398, true, 97072350, 17, 763275929760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1017

#print axioms CongruentPoints1017.on_curve
#print axioms CongruentPoints1017.indep
#print axioms CongruentPoints1017.count
