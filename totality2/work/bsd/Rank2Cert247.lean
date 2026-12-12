/-
  bsd/Rank2Cert247.lean — T39 cycle 615 (goal G328): rank ≥ 2 for 1 of the 6 congruent curves in 50001–50200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert247
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (50089, (true, 78185666689, 1145, 11865521232915012), (true, 172022692995754225, 1439633, 56891118027078147327501180))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert247

#print axioms Rank2Cert247.on_curve
#print axioms Rank2Cert247.indep
#print axioms Rank2Cert247.count
