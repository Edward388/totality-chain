/-
  bsd/CongruentPoints636.lean — T39 goal G831: points for congruent curves in 126001–126200 with Tunnell A = 2B
  (n = 126015, 126021, 126026, 126038, 126047, 126061, 126087, 126105, 126110, 126145, 126169), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints636
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (126015, true, 787803775, 51, 20107330604900),
   (126021, true, 44989497, 2, 301744556379),
   (126026, false, 1111952042, 287, 344160455521968),
   (126038, false, 905858, 3, 649821880),
   (126047, true, 12621399025, 311, 366969008886480),
   (126061, true, 21755293362049, 4050, 101012919271555426343),
   (126087, true, 107534805625, 678, 29702751325561925),
   (126105, true, 1537305, 1, 1899651600),
   (126110, false, 86490, 11, 4487566200),
   (126145, false, 122500, 1, 10536750),
   (126169, true, 84830307653569, 11651, 765226037032468928280)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints636

#print axioms CongruentPoints636.on_curve
#print axioms CongruentPoints636.indep
#print axioms CongruentPoints636.count
