/-
  bsd/Rank2Cert664.lean — T39 cycle 1520 (goal G837): rank ≥ 2 for 2 of the 7 congruent curves in 133401–133600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert664
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (133529, (true, 290393536, 45, 1804593175784), (false, 87445391, 90, 10081032413023)),
   (133586, (false, 578, 3, 28904624), (false, 2011712, 9, 15079617712))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert664

#print axioms Rank2Cert664.on_curve
#print axioms Rank2Cert664.indep
#print axioms Rank2Cert664.count
