/-
  bsd/CongruentPoints1028.lean — T39 goal G888: points for congruent curves in 204401–204600 with Tunnell A = 2B
  (n = 204414, 204445, 204455, 204470, 204486, 204510, 204578, 204594), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1028
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (204414, true, 376957, 1, 194455961),
   (204445, true, 607600, 1, 446000100),
   (204455, true, 342426322249482025, 779271, 186742852410225883641851800),
   (204470, false, 74420, 1, 51953700),
   (204486, true, 10928690504449, 6750, 18884452823647023457),
   (204510, false, 34543779, 13, 6629509431),
   (204578, false, 600848, 3, 1349063560),
   (204594, true, 494832, 1, 316939896)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1028

#print axioms CongruentPoints1028.on_curve
#print axioms CongruentPoints1028.indep
#print axioms CongruentPoints1028.count
