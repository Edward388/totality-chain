/-
  bsd/Rank2Cert347.lean — T39 cycle 785 (goal G496): rank ≥ 2 for 4 of the 4 congruent curves in 70001–70200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert347
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (70057, (true, 235897690249, 1835, 30619483573068), (true, 558413054485225, 72581, 9902942051768652018540)),
   (70081, (true, 132278417401, 265, 48076483813015476), (false, 721022423, 257, 122774185316244)),
   (70161, (true, 19153953, 4, 83683620657), (true, 7569518702886361, 16049, 658568815077965034232340)),
   (70195, (true, 71548225225, 682, 17029294605721725), (true, 338177946096, 1259, 185711875510037844))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert347

#print axioms Rank2Cert347.on_curve
#print axioms Rank2Cert347.indep
#print axioms Rank2Cert347.count
