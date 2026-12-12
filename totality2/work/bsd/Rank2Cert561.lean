/-
  bsd/Rank2Cert561.lean — T39 cycle 1298 (goal G784): rank ≥ 2 for 4 of the 8 congruent curves in 112801–113000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert561
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (112931, (true, 1221025, 2, 1253504265), (true, 992069, 1, 981704100)),
   (112938, (true, 122955882, 17, 1314488206080), (false, 4062282, 17, 65272903920)),
   (112955, (true, 411845, 1, 254167200), (true, 73702225, 22, 424344402225)),
   (112970, (true, 1017280, 3, 33734800), (false, 146071, 2, 163433067))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert561

#print axioms Rank2Cert561.on_curve
#print axioms Rank2Cert561.indep
#print axioms Rank2Cert561.count
