/-
  bsd/CongruentPoints161.lean — T39 goal G223: points for congruent curves in 31001–31200 with Tunnell A = 2B
  (n = 31001, 31031, 31049, 31061, 31062, 31065, 31071, 31081, 31098, 31109, 31119, 31134, 31141, 31146, 31169, 31174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints161
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (31001, true, 325357300801, 1750, 177507162449034951),
   (31031, true, 112112, 1, 36072036),
   (31049, true, 14146700625, 166, 1679527085612175),
   (31061, false, 16900, 1, 3387930),
   (31062, true, 369762048, 61, 6753934908000),
   (31065, true, 297025, 3, 54652600),
   (31071, false, 15876, 13, 661622850),
   (31081, true, 6979556353225, 11928, 14265955599306252155),
   (31098, true, 3330625, 4, 6010179425),
   (31109, true, 36517, 1, 3654456),
   (31119, true, 981290341201, 5473, 303816251026186120),
   (31134, false, 4183350, 173, 1905833037960),
   (31141, true, 12251371, 9, 41963463080),
   (31146, false, 3716756, 967, 56148382459700),
   (31169, true, 7873119, 1, 22091073480),
   (31174, true, 2007889, 6, 2359269575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints161

#print axioms CongruentPoints161.on_curve
#print axioms CongruentPoints161.indep
#print axioms CongruentPoints161.count
