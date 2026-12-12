/-
  bsd/Rank2Cert349.lean — T39 cycle 791 (goal G502): rank ≥ 2 for 1 of the 8 congruent curves in 70401–70600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert349
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (70577, (true, 371876773489, 175, 226772947902899112), (true, 6530363577742225, 273004, 312728683329185679894585))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert349

#print axioms Rank2Cert349.on_curve
#print axioms Rank2Cert349.indep
#print axioms Rank2Cert349.count
