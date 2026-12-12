/-
  bsd/CongruentPoints1042.lean — T39 goal G889: points for congruent curves in 207201–207400 with Tunnell A = 2B
  (n = 207209, 207235, 207274, 207334, 207366, 207385, 207389, 207390, 207391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1042
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (207209, false, 47524, 5, 1129241526),
   (207235, false, 4220991, 8, 25832201823),
   (207274, true, 157534654740961, 27370, 333881001747546058959),
   (207334, false, 46953790643, 1993, 178161324447464001),
   (207366, true, 3915558, 1, 7737142608),
   (207385, true, 231361, 1, 49333284),
   (207389, true, 534452512096441, 50762, 179735237251234025115),
   (207390, false, 4382413394, 363, 1785666038965696),
   (207391, false, 190463, 1, 35815416)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1042

#print axioms CongruentPoints1042.on_curve
#print axioms CongruentPoints1042.indep
#print axioms CongruentPoints1042.count
