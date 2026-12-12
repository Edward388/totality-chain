/-
  bsd/Rank2Cert837.lean — T39 cycle 2012 (goal G870): rank ≥ 2 for 1 of the 5 congruent curves in 168001–168200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert837
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (168010, (true, 11159644225, 132, 1137612009910175), (true, 292690739163018001, 57204, 158348045050989267769054201))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert837

#print axioms Rank2Cert837.on_curve
#print axioms Rank2Cert837.indep
#print axioms Rank2Cert837.count
