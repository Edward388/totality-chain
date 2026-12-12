/-
  bsd/Rank2Cert533.lean — T39 cycle 1236 (goal G780): rank ≥ 2 for 2 of the 6 congruent curves in 107201–107400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert533
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (107322, (true, 33596250, 1, 194730505200), (true, 4475645457070225, 106304, 288219251373763262230585)),
   (107355, (false, 2705295, 8, 10387938825), (true, 2605160916763729, 63630, 131105637052572051952433))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert533

#print axioms Rank2Cert533.on_curve
#print axioms Rank2Cert533.indep
#print axioms Rank2Cert533.count
