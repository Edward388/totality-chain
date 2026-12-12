/-
  bsd/Rank2Cert835.lean — T39 cycle 2008 (goal G869): rank ≥ 2 for 3 of the 6 congruent curves in 167601–167800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert835
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (167610, (false, 28851446784, 793, 17219396625471936), (false, 5704610790, 209, 346610138504400)),
   (167739, (false, 7248579, 55, 1365971217156), (true, 291525, 1, 128737440)),
   (167754, (true, 295650, 1, 132372360), (true, 90888066, 23, 187187946120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert835

#print axioms Rank2Cert835.on_curve
#print axioms Rank2Cert835.indep
#print axioms Rank2Cert835.count
