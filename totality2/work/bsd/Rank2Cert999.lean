/-
  bsd/Rank2Cert999.lean — T39 cycle 2354 (goal G886): rank ≥ 2 for 2 of the 7 congruent curves in 200401–200600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert999
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (200449, (false, 3254416, 5, 6874436052), (true, 124471368025, 788, 341519679345315)),
   (200499, (false, 217671, 2, 360127845), (true, 865411016501161, 15250, 25421566958693745635341))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert999

#print axioms Rank2Cert999.on_curve
#print axioms Rank2Cert999.indep
#print axioms Rank2Cert999.count
