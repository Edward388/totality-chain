/-
  bsd/Rank2Cert694.lean — T39 cycle 1580 (goal G841): rank ≥ 2 for 2 of the 8 congruent curves in 139401–139600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert694
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (139555, (true, 2157961, 2, 3062146659), (true, 25214575581, 127, 3987862001414304)),
   (139570, (false, 306, 1, 2441472), (true, 51076821708025, 3078, 364913738851215769325))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert694

#print axioms Rank2Cert694.on_curve
#print axioms Rank2Cert694.indep
#print axioms Rank2Cert694.count
