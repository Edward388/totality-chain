/-
  bsd/Rank2Cert523.lean — T39 cycle 1214 (goal G779): rank ≥ 2 for 3 of the 10 congruent curves in 105201–105400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert523
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (105266, (true, 188498, 1, 67888752), (true, 37948393, 18, 102498609493)),
   (105315, (true, 1221025, 2, 1266390775), (true, 107100, 1, 6372450)),
   (105369, (true, 1359897, 1, 1581071184), (false, 10435623, 1297, 572600865946824))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert523

#print axioms Rank2Cert523.on_curve
#print axioms Rank2Cert523.indep
#print axioms Rank2Cert523.count
