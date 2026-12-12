/-
  bsd/CongruentPoints607.lean — T39 goal G815: points for congruent curves in 120201–120400 with Tunnell A = 2B
  (n = 120230, 120235, 120237, 120241, 120265, 120270, 120286, 120290, 120309, 120315, 120326, 120341, 120346, 120359, 120379), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints607
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (120230, false, 103499, 1, 19682949),
   (120235, true, 67655313331225, 12648, 533521566056784499075),
   (120237, false, 49827214775, 734, 9240046341210685),
   (120241, true, 47264043763225, 1389, 324930951502608945520),
   (120265, false, 281735, 7, 3124344000),
   (120270, true, 126150, 1, 13519800),
   (120286, true, 488373152569, 1652, 252690386489246355),
   (120290, true, 894010, 1, 837618600),
   (120309, false, 50621444, 1305, 1457761216799546),
   (120315, false, 54756, 1, 25069122),
   (120326, false, 2337122, 9, 14465241512),
   (120341, false, 33813, 1, 21237216),
   (120346, true, 282796, 1, 136089780),
   (120359, true, 179605911334369, 30972, 1843803017428449418705),
   (120379, true, 98075709, 23, 738686614380)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints607

#print axioms CongruentPoints607.on_curve
#print axioms CongruentPoints607.indep
#print axioms CongruentPoints607.count
