/-
  bsd/Rank2Cert173.lean — T39 cycle 532 (goal G246): rank ≥ 2 for 3 of the 12 congruent curves in 35201–35400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert173
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (35282, (false, 23, 6, 6091435), (false, 650511875, 1603, 2312260045952025)),
   (35371, (true, 11902912, 9, 39858388696), (false, 564975, 4, 24779385)),
   (35394, (true, 2167362, 1, 3190356864), (false, 137514018, 1537, 980506055402064))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert173

#print axioms Rank2Cert173.on_curve
#print axioms Rank2Cert173.indep
#print axioms Rank2Cert173.count
