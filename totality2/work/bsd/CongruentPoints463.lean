/-
  bsd/CongruentPoints463.lean — T39 goal G705: points for congruent curves in 91401–91600 with Tunnell A = 2B
  (n = 91403, 91417, 91430, 91455, 91470, 91486, 91490, 91531, 91542, 91546, 91574, 91587, 91590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints463
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (91403, false, 153295471, 80, 6989667008583),
   (91417, false, 1608614777, 191, 117169453881480),
   (91430, true, 2301289, 4, 2694933813),
   (91455, true, 79657305, 2, 710941447125),
   (91470, false, 2166, 1, 4255848),
   (91486, true, 28086202, 17, 50218129176),
   (91490, false, 138826814, 39, 112760701984),
   (91531, true, 2440251, 5, 1324242876),
   (91542, true, 36754113, 8, 219973366305),
   (91546, true, 1789333, 3, 2124681013),
   (91574, true, 801378, 1, 712692168),
   (91587, true, 4966733732689, 3220, 10864749839154669863),
   (91590, false, 1840391, 6, 3711451373)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints463

#print axioms CongruentPoints463.on_curve
#print axioms CongruentPoints463.indep
#print axioms CongruentPoints463.count
