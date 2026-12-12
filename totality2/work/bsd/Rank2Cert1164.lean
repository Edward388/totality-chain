/-
  bsd/Rank2Cert1164.lean — T39 cycle 2684 (goal G902): rank ≥ 2 for 1 of the 4 congruent curves in 233401–233600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1164
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (233521, (true, 4192951009, 86, 247402987296855), (true, 35575855503065641, 58286, 6708493751468919398300685))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1164

#print axioms Rank2Cert1164.on_curve
#print axioms Rank2Cert1164.indep
#print axioms Rank2Cert1164.count
