/-
  bsd/Rank2Cert3.lean — T39 cycle 325 (goal G60): rank ≥ 2 for 11 of the 12 congruent curves in 1201–1400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 5000 / 15000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert3
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (1201, (true, 1442401, 7, 1730881200), (true, 9836813420984386225, 80068128, 19201304550791104102427878295)),
   (1217, (false, 2262016, 65, 6944775648), (true, 215950737025, 5663, 98700852266750880)),
   (1241, (true, 2809, 1, 133560), (true, 1540081, 21, 1786493960)),
   (1249, (false, 101761, 17, 110476080), (true, 7726038890656321, 1464527, 636972589666349845140960)),
   (1321, (true, 2151197161, 721, 94554453112680), (true, 12607921225, 2952, 577398738544955)),
   (1330, (true, 19845, 1, 2789325), (true, 1137150, 13, 1188700800)),
   (1339, (true, 142129, 6, 50406785), (true, 28717, 1, 4861116)),
   (1346, (false, 7056, 17, 32670120), (true, 227138, 1, 108249792)),
   (1379, (true, 38809, 2, 7567755), (true, 10726865212, 2763, 213188912401654)),
   (1387, (true, 3330625, 48, 1712873825), (true, 61218475, 31, 478873488960)),
   (1393, (true, 970225, 1, 955670640), (true, 5286127, 31, 11757465720))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 11 := rfl

end Rank2Cert3

#print axioms Rank2Cert3.on_curve
#print axioms Rank2Cert3.indep
#print axioms Rank2Cert3.count
