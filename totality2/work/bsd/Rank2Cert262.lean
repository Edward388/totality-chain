/-
  bsd/Rank2Cert262.lean — T39 cycle 630 (goal G343): rank ≥ 2 for 3 of the 8 congruent curves in 53001–53200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert262
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (53074, (true, 58482, 1, 5939856), (true, 29275904, 23, 44882439840)),
   (53105, (true, 64220, 1, 9151350), (true, 156863726475625, 54309, 106871052051068851000)),
   (53193, (true, 1266993, 1, 1424879820), (true, 30131752225, 39, 5230401355000340))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert262

#print axioms Rank2Cert262.on_curve
#print axioms Rank2Cert262.indep
#print axioms Rank2Cert262.count
