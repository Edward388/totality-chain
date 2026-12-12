/-
  bsd/Rank2Cert96.lean — T39 cycle 446 (goal G163): rank ≥ 2 for 4 of the 6 congruent curves in 19801–20000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert96
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (19810, (true, 259210, 3, 95795000), (false, 52094, 9, 366044896)),
   (19866, (true, 63525, 1, 15207885), (true, 40678, 1, 7159328)),
   (19947, (false, 14400, 1, 1656360), (true, 22458395862841, 15850, 103747732555851490139)),
   (19995, (true, 83205, 1, 23297400), (false, 114371555, 169, 5983629501500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert96

#print axioms Rank2Cert96.on_curve
#print axioms Rank2Cert96.indep
#print axioms Rank2Cert96.count
