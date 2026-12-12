/-
  bsd/CongruentPoints28.lean — T39 goal G80: points for congruent curves in 5001–5200 with Tunnell A = 2B
  (n = 5002, 5005, 5015, 5037, 5055, 5065, 5066, 5069, 5073, 5078, 5105, 5109, 5110, 5111, 5115, 5134, 5135, 5138, 5141, 5159, 5161, 5181, 5185, 5190, 5195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints28
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (5002, true, 12821131402, 351, 1450064355824800),
   (5005, true, 43120, 1, 8893500),
   (5015, true, 82981444225, 1242, 23799948835542425),
   (5037, true, 15987, 1, 1918440),
   (5055, false, 23409, 5, 19000764),
   (5065, true, 1026169, 3, 1038483028),
   (5066, true, 1519817, 2, 1873476891),
   (5069, true, 19573, 1, 2644908),
   (5073, false, 938961, 65, 20749049712),
   (5078, false, 1922, 51, 579041560),
   (5105, false, 476100, 149, 78201222450),
   (5109, true, 2007889, 2, 2845031345),
   (5110, true, 16940, 1, 2102100),
   (5111, false, 2732409, 37, 10647601140),
   (5115, true, 95139, 1, 29302812),
   (5134, true, 8978, 1, 697872),
   (5135, true, 142129, 5, 22995492),
   (5138, true, 69938, 1, 18445680),
   (5141, true, 7532837, 7, 20663071416),
   (5159, false, 83167, 8, 92148273),
   (5161, true, 157609, 5, 35934852),
   (5181, true, 24649, 2, 2095165),
   (5185, true, 48841, 3, 3185936),
   (5190, false, 7056, 5, 10882872),
   (5195, true, 9245, 1, 735300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 25 := rfl

end CongruentPoints28

#print axioms CongruentPoints28.on_curve
#print axioms CongruentPoints28.indep
#print axioms CongruentPoints28.count
