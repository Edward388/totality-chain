/-
  bsd/Rank2Cert27.lean — T39 cycle 361 (goal G85): rank ≥ 2 for 7 of the 9 congruent curves in 6001–6200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert27
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (6001, (true, 124609, 4, 28037025), (true, 40817, 1, 8156736)),
   (6010, (false, 114490, 7, 91806000), (true, 717085482481, 8424, 488158700102581321)),
   (6058, (true, 4264650, 23, 5810706720), (true, 198285076587015625, 196238, 88294721998680969423742875)),
   (6065, (true, 1471369, 7, 1747986372), (true, 4779579750625, 27837, 1901689318142850500)),
   (6083, (false, 2630383, 32, 9157530375), (true, 145475, 1, 55437360)),
   (6090, (true, 7350, 1, 352800), (true, 6525, 1, 189225)),
   (6106, (true, 299538, 7, 7854552), (false, 7967975, 114, 222864046685))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert27

#print axioms Rank2Cert27.on_curve
#print axioms Rank2Cert27.indep
#print axioms Rank2Cert27.count
