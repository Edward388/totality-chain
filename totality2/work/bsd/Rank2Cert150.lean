/-
  bsd/Rank2Cert150.lean — T39 cycle 505 (goal G221): rank ≥ 2 for 3 of the 6 congruent curves in 30601–30800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert150
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (30617, (true, 11969669397841, 7515, 40977352635630501736), (true, 119652953, 47, 1079690879400)),
   (30705, (true, 423729, 2, 263983167), (true, 206429379025, 2002, 75300616806533425)),
   (30745, (true, 406780, 3, 190169650), (true, 37404643705, 1004, 4050564296653875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert150

#print axioms Rank2Cert150.on_curve
#print axioms Rank2Cert150.indep
#print axioms Rank2Cert150.count
