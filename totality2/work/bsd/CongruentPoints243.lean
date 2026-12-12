/-
  bsd/CongruentPoints243.lean — T39 goal G313: points for congruent curves in 47401–47600 with Tunnell A = 2B
  (n = 47410, 47413, 47417, 47422, 47437, 47474, 47478, 47495, 47509, 47510, 47517, 47523, 47535, 47539, 47541, 47559, 47561, 47567, 47571, 47573, 47585, 47586, 47589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints243
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (47410, true, 10020010, 9, 29295866600),
   (47413, false, 28900, 1, 6389790),
   (47417, true, 4516512025, 287, 152430357839880),
   (47422, true, 3106141, 5, 5059903689),
   (47437, false, 4356, 5, 78270522),
   (47474, true, 59248, 1, 8628312),
   (47478, false, 417698, 3, 58221800),
   (47495, true, 126099225, 17, 1407603615600),
   (47509, true, 867328, 1, 806533728),
   (47510, true, 823690, 1, 746314800),
   (47517, true, 2964525, 7, 3159488520),
   (47523, false, 5235123, 151, 2479226010120),
   (47535, true, 13852815, 17, 6635512800),
   (47539, true, 16903380169, 136, 2194683850390395),
   (47541, true, 284089, 2, 112492315),
   (47559, true, 61884, 1, 9849870),
   (47561, false, 1230848631, 161, 2450373652560),
   (47567, true, 7091185491017329, 78565, 596630829481999299359892),
   (47571, false, 170973, 23, 10405230264),
   (47573, true, 577170113653225, 103726, 6407944946190839609235),
   (47585, true, 87703225, 39, 463870738700),
   (47586, true, 4201164, 7, 7162984620),
   (47589, false, 8523303, 26, 90563471019)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints243

#print axioms CongruentPoints243.on_curve
#print axioms CongruentPoints243.indep
#print axioms CongruentPoints243.count
