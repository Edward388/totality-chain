/-
  bsd/CongruentPoints854.lean — T39 goal G870: points for congruent curves in 169601–169800 with Tunnell A = 2B
  (n = 169617, 169634, 169645, 169653, 169694, 169711, 169719, 169730, 169743, 169746, 169761, 169762, 169773, 169782, 169790, 169795, 169799), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints854
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (169617, true, 452025, 1, 281701980),
   (169634, false, 41616, 1, 33547800),
   (169645, true, 111117475, 23, 690706224600),
   (169653, true, 8761896025, 24, 820106267749795),
   (169694, true, 176418, 1, 20262528),
   (169711, true, 394684144375, 1391, 137566149683352300),
   (169719, true, 521163241, 6, 11896817985325),
   (169730, false, 171875, 3, 629275625),
   (169743, true, 216832, 1, 62825840),
   (169746, false, 831744, 5, 3795143904),
   (169761, true, 23618678169, 302, 2741099888163915),
   (169762, true, 7928151695548561, 183910, 486772512080990413033191),
   (169773, true, 183027, 1, 29254680),
   (169782, false, 121104, 5, 1476502056),
   (169790, false, 166410, 1, 13751400),
   (169795, true, 206045, 1, 52983000),
   (169799, true, 4633087, 3, 9414432784)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints854

#print axioms CongruentPoints854.on_curve
#print axioms CongruentPoints854.indep
#print axioms CongruentPoints854.count
