/-
  bsd/Rank2Cert919.lean — T39 cycle 2188 (goal G878): rank ≥ 2 for 2 of the 5 congruent curves in 184401–184600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert919
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (184506, (false, 69135738, 71, 7712148369744), (true, 26221150, 9, 110325679640)),
   (184569, (false, 45177, 1, 38036592), (true, 186543, 1, 11690028))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert919

#print axioms Rank2Cert919.on_curve
#print axioms Rank2Cert919.indep
#print axioms Rank2Cert919.count
