/-
  bsd/Rank2Cert896.lean — T39 cycle 2138 (goal G875): rank ≥ 2 for 4 of the 8 congruent curves in 179801–180000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert896
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (179809, (true, 3898559, 1, 7689423000), (true, 411692400, 47, 2197000698060)),
   (179914, (false, 21602531, 155, 20089783207047), (true, 1934534302, 93, 50553103625704)),
   (179945, (true, 198505, 1, 37340400), (true, 37862545, 2, 232935785775)),
   (179970, (true, 15423429, 1, 60567805683), (false, 2228442531, 947, 7618323215926647))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert896

#print axioms Rank2Cert896.on_curve
#print axioms Rank2Cert896.indep
#print axioms Rank2Cert896.count
