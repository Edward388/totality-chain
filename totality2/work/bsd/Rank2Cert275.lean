/-
  bsd/Rank2Cert275.lean — T39 cycle 645 (goal G357): rank ≥ 2 for 3 of the 8 congruent curves in 55601–55800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert275
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (55705, (false, 1002001, 17, 16083599532), (true, 29156684494249, 15763, 138566584049350508532)),
   (55731, (false, 242064, 37, 37537314660), (true, 238918849, 2, 3692967041465)),
   (55794, (false, 305762, 3, 220254992), (false, 32994366096, 1271, 15235477826247000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert275

#print axioms Rank2Cert275.on_curve
#print axioms Rank2Cert275.indep
#print axioms Rank2Cert275.count
