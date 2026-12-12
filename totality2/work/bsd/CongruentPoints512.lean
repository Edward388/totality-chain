/-
  bsd/CongruentPoints512.lean — T39 goal G767: points for congruent curves in 101201–101400 with Tunnell A = 2B
  (n = 101201, 101215, 101235, 101238, 101242, 101246, 101255, 101257, 101261, 101278, 101282, 101303, 101310, 101335, 101346, 101361, 101371), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints512
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (101201, false, 270400, 17, 15207836280),
   (101215, true, 13218679, 9, 37699672508),
   (101235, true, 13396765, 7, 45549001000),
   (101238, true, 10944138, 7, 32272429680),
   (101242, true, 103058, 1, 6183480),
   (101246, true, 2500336, 3, 3681744760),
   (101255, true, 186410455, 9, 2542638606200),
   (101257, false, 1792921, 85, 979585121892),
   (101261, true, 500805363299761, 62750, 6781411091927193170241),
   (101278, true, 157922, 1, 48152160),
   (101282, false, 3600, 1, 6073080),
   (101303, true, 1560753, 1, 1945738740),
   (101310, true, 2196150, 1, 3251100600),
   (101335, true, 322516089025, 1784, 584681876298975),
   (101346, false, 30926, 5, 445529168),
   (101361, true, 90920817, 28, 421236145161),
   (101371, true, 10907217, 4, 35621758809)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints512

#print axioms CongruentPoints512.on_curve
#print axioms CongruentPoints512.indep
#print axioms CongruentPoints512.count
