/-
  bsd/Rank2Cert189.lean — T39 cycle 549 (goal G263): rank ≥ 2 for 4 of the 8 congruent curves in 38401–38600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert189
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (38409, (true, 170097, 2, 30107169), (true, 184074688, 53, 2023457986648)),
   (38410, (false, 9610, 1, 3645600), (false, 14169150, 41, 237119065800)),
   (38570, (true, 129605, 1, 44544675), (false, 47069204, 57, 796789037044)),
   (38595, (false, 1734605, 9, 3425388400), (true, 9791164, 11, 26927948438))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert189

#print axioms Rank2Cert189.on_curve
#print axioms Rank2Cert189.indep
#print axioms Rank2Cert189.count
