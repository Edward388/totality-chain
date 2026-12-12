/-
  bsd/Rank2Cert591.lean — T39 cycle 1366 (goal G806): rank ≥ 2 for 2 of the 5 congruent curves in 118801–119000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert591
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (118929, (true, 86652348, 23, 554672532798), (true, 178467830625, 142, 75387736925853975)),
   (118985, (true, 489985, 2, 81531225), (true, 3303337116862225, 71409, 186628214196436594012300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert591

#print axioms Rank2Cert591.on_curve
#print axioms Rank2Cert591.indep
#print axioms Rank2Cert591.count
