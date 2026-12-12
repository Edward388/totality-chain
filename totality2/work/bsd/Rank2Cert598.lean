/-
  bsd/Rank2Cert598.lean — T39 cycle 1380 (goal G815): rank ≥ 2 for 1 of the 9 congruent curves in 120201–120400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert598
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (120241, (true, 47264043763225, 1389, 324930951502608945520), (false, 229096097, 489, 435176421006392))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert598

#print axioms Rank2Cert598.on_curve
#print axioms Rank2Cert598.indep
#print axioms Rank2Cert598.count
