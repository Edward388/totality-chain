/-
  bsd/Rank2Cert181.lean — T39 cycle 540 (goal G254): rank ≥ 2 for 3 of the 6 congruent curves in 36801–37000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert181
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (36865, (true, 206236781689, 1573, 84000152733170088), (true, 106016779638025, 46787, 707938396551551415600)),
   (36889, (true, 994009, 5, 369771348), (true, 21248827026025, 23693, 21959376682149905460)),
   (36890, (true, 11212460, 17, 11627479500), (true, 81685, 1, 20829675))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert181

#print axioms Rank2Cert181.on_curve
#print axioms Rank2Cert181.indep
#print axioms Rank2Cert181.count
