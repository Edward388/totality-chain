/-
  bsd/Rank2Cert1024.lean — T39 cycle 2404 (goal G888): rank ≥ 2 for 2 of the 8 congruent curves in 205401–205600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1024
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (205530, (true, 1221025, 2, 997577425), (true, 225420, 1, 43956900)),
   (205561, (true, 310487762401, 671, 165143105181106620), (false, 378665775, 112, 49633017960345))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1024

#print axioms Rank2Cert1024.on_curve
#print axioms Rank2Cert1024.indep
#print axioms Rank2Cert1024.count
