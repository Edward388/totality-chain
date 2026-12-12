/-
  bsd/Rank2Cert476.lean — T39 cycle 1110 (goal G730): rank ≥ 2 for 4 of the 9 congruent curves in 95801–96000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert476
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (95810, (true, 1656490, 3, 1820348200), (true, 2740166, 5, 2203093464)),
   (95849, (true, 408888841, 65, 1143129204264), (true, 456659212368391201, 459765, 308290725896810210846843824)),
   (95865, (true, 103335, 1, 12400200), (true, 333564, 1, 184522338)),
   (95914, (true, 7204617, 2, 19310775099), (false, 9386, 1, 9247680))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert476

#print axioms Rank2Cert476.on_curve
#print axioms Rank2Cert476.indep
#print axioms Rank2Cert476.count
