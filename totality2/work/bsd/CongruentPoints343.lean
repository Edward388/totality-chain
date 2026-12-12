/-
  bsd/CongruentPoints343.lean — T39 goal G455: points for congruent curves in 67401–67600 with Tunnell A = 2B
  (n = 67403, 67405, 67438, 67445, 67470, 67479, 67490, 67503, 67513, 67529, 67541, 67542, 67557, 67574, 67587, 67595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints343
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (67403, true, 242114707191237841, 758810, 117592392638672924104277361),
   (67405, true, 46347570489025, 18762, 271045877219514458425),
   (67438, false, 522242, 3, 223490960),
   (67445, true, 39940929, 20, 186138042783),
   (67470, true, 3890770, 7, 4046400800),
   (67479, false, 957156, 19, 23813964090),
   (67490, true, 62609266, 27, 306378097136),
   (67503, false, 900, 1, 2024910),
   (67513, true, 696888109855080025, 2213952, 511987005105741370787323555),
   (67529, true, 35887679289, 454, 6266420292897765),
   (67541, false, 220900, 17, 9173506530),
   (67542, false, 20667, 1, 9244125),
   (67557, true, 36320895100, 597, 5182459586758090),
   (67574, true, 67626, 1, 689520),
   (67587, true, 1406625025, 34, 52674027729895),
   (67595, false, 581405, 3, 136536400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints343

#print axioms CongruentPoints343.on_curve
#print axioms CongruentPoints343.indep
#print axioms CongruentPoints343.count
