/-
  bsd/Rank2Cert731.lean — T39 cycle 1654 (goal G845): rank ≥ 2 for 2 of the 5 congruent curves in 146801–147000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert731
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (146890, (true, 18741610, 9, 62688152800), (true, 117711415754086729, 860574, 15426966071571588269253467)),
   (146985, (true, 180625, 1, 44616500), (false, 3592256, 5, 1466356472))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert731

#print axioms Rank2Cert731.on_curve
#print axioms Rank2Cert731.indep
#print axioms Rank2Cert731.count
