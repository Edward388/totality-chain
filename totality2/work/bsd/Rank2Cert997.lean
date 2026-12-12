/-
  bsd/Rank2Cert997.lean — T39 cycle 2350 (goal G886): rank ≥ 2 for 2 of the 8 congruent curves in 200001–200200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert997
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (200010, (true, 4520226, 1, 9600960024), (false, 2763197475, 119, 32696751188025)),
   (200130, (false, 23261294, 27, 694648720304), (true, 836670, 1, 743083200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert997

#print axioms Rank2Cert997.on_curve
#print axioms Rank2Cert997.indep
#print axioms Rank2Cert997.count
