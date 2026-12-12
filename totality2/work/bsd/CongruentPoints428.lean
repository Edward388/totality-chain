/-
  bsd/CongruentPoints428.lean — T39 goal G649: points for congruent curves in 84401–84600 with Tunnell A = 2B
  (n = 84413, 84434, 84449, 84455, 84461, 84507, 84534, 84535, 84545, 84565, 84570, 84581, 84585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints428
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (84413, true, 21831292, 3, 101942676710),
   (84434, true, 983053, 3, 618340337),
   (84449, true, 2061042110689, 3969, 2259988443745248320),
   (84455, false, 1391285889, 419, 550606290656184),
   (84461, true, 20038452403489, 15010, 28110432162740258487),
   (84507, true, 140028099, 5, 1656812467368),
   (84534, true, 102966, 1, 18864000),
   (84535, true, 10920385, 9, 28112191100),
   (84545, false, 18496, 1, 11219592),
   (84565, true, 1900665, 2, 2578513275),
   (84570, false, 54150, 1, 15116400),
   (84581, false, 83167, 4, 389535153),
   (84585, true, 10634460, 11, 9418127850)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints428

#print axioms CongruentPoints428.on_curve
#print axioms CongruentPoints428.indep
#print axioms CongruentPoints428.count
