/-
  bsd/Rank2Cert18.lean — T39 cycle 346 (goal G76): rank ≥ 2 for 7 of the 8 congruent curves in 4201–4400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert18
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (4218, (true, 4332, 1, 64980), (true, 71179453, 127, 176598173015)),
   (4242, (true, 3366006, 5, 6172437096), (true, 32133150, 13, 182104987680)),
   (4249, (true, 243049, 7, 61822200), (false, 8100056263, 4673, 8318807309299656)),
   (4290, (true, 59290, 1, 14399000), (true, 5850, 1, 304200)),
   (4305, (true, 42025, 2, 7858675), (true, 18081, 2, 741321)),
   (4370, (true, 23805, 1, 3610425), (true, 1969996, 3, 2764467244)),
   (4379, (false, 2280100, 701, 3249284094210), (true, 593021, 7, 425731020))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert18

#print axioms Rank2Cert18.on_curve
#print axioms Rank2Cert18.indep
#print axioms Rank2Cert18.count
