/-
  bsd/Rank2Cert1127.lean — T39 cycle 2610 (goal G899): rank ≥ 2 for 2 of the 6 congruent curves in 226001–226200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1127
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (226051, (false, 2346687, 4, 4216015713), (true, 8746243, 1, 25857540192)),
   (226185, (false, 27735, 1, 37384200), (true, 595281687025, 334, 458873830387792225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1127

#print axioms Rank2Cert1127.on_curve
#print axioms Rank2Cert1127.indep
#print axioms Rank2Cert1127.count
