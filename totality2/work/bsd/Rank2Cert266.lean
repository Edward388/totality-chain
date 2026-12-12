/-
  bsd/Rank2Cert266.lean — T39 cycle 634 (goal G347): rank ≥ 2 for 3 of the 10 congruent curves in 53801–54000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert266
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (53859, (true, 99940009, 18, 983752135795), (true, 7096546081, 350, 220173134246729)),
   (53970, (true, 1387029, 5, 378658917), (true, 666030, 1, 541764000)),
   (53985, (true, 55815, 1, 3348900), (true, 44160921025, 847, 4458969600763600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert266

#print axioms Rank2Cert266.on_curve
#print axioms Rank2Cert266.indep
#print axioms Rank2Cert266.count
