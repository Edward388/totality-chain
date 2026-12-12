/-
  bsd/Rank2Cert509.lean — T39 cycle 1184 (goal G772): rank ≥ 2 for 2 of the 4 congruent curves in 102401–102600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert509
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (102466, (true, 9020557, 9, 10612192591), (false, 11466350, 69, 1651469528240)),
   (102490, (true, 1918225, 2, 2595358425), (true, 59354111290, 207, 14420628082084400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert509

#print axioms Rank2Cert509.on_curve
#print axioms Rank2Cert509.indep
#print axioms Rank2Cert509.count
