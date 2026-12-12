/-
  bsd/Rank2Cert666.lean — T39 cycle 1524 (goal G837): rank ≥ 2 for 4 of the 9 congruent curves in 133801–134000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert666
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (133835, (true, 707281, 2, 388736271), (true, 29214131440, 359, 4030067428658700)),
   (133841, (false, 419033, 3, 731049776), (true, 11347763267846168641, 5479449, 35749467383499255294776913920)),
   (133889, (true, 2664823, 3, 3879982288), (false, 113432193, 47, 2909106810456)),
   (133986, (true, 2472850, 3, 3394936720), (true, 2652989793, 2, 136648025205903))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert666

#print axioms Rank2Cert666.on_curve
#print axioms Rank2Cert666.indep
#print axioms Rank2Cert666.count
