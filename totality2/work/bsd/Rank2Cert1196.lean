/-
  bsd/Rank2Cert1196.lean — T39 cycle 2760 (goal G905): rank ≥ 2 for 3 of the 8 congruent curves in 239801–240000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1196
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (239835, (false, 2558535, 76, 2215821064275), (true, 744969244, 15, 20279868630722)),
   (239946, (true, 247254, 1, 29670480), (true, 258528520849, 62, 131449799538645785)),
   (239970, (false, 6072020, 7, 24812576900), (false, 196532466, 37, 3690479162448))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1196

#print axioms Rank2Cert1196.on_curve
#print axioms Rank2Cert1196.indep
#print axioms Rank2Cert1196.count
