/-
  bsd/Rank2Cert469.lean — T39 cycle 1096 (goal G723): rank ≥ 2 for 2 of the 5 congruent curves in 94401–94600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert469
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (94402, (false, 476847, 8, 4159046745), (true, 8266918, 3, 23643385480)),
   (94546, (false, 4851776, 9, 13051418480), (true, 13991341225, 124, 1646008224917355))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert469

#print axioms Rank2Cert469.on_curve
#print axioms Rank2Cert469.indep
#print axioms Rank2Cert469.count
