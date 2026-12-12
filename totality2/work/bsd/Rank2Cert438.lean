/-
  bsd/Rank2Cert438.lean — T39 cycle 1026 (goal G679): rank ≥ 2 for 3 of the 4 congruent curves in 88201–88400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert438
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (88242, (true, 889350, 1, 834566040), (false, 43552278, 71, 2921499808920)),
   (88314, (true, 644805606, 73, 11192710152960), (true, 1173207333, 67, 37821059068653)),
   (88395, (false, 3049805, 63, 612672553900), (false, 696024431, 172, 66503123224903))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert438

#print axioms Rank2Cert438.on_curve
#print axioms Rank2Cert438.indep
#print axioms Rank2Cert438.count
