/-
  bsd/Rank2Cert136.lean — T39 cycle 488 (goal G205): rank ≥ 2 for 3 of the 9 congruent curves in 27801–28000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert136
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (27811, (false, 1764, 1, 1165710), (false, 10955007, 484, 21563191710207)),
   (27898, (false, 2650384, 25, 28056362664), (false, 231572714, 165, 11007736830784)),
   (27921, (true, 24053737700521, 21957, 97767950707941510320), (false, 246504464, 105, 2894777420284))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert136

#print axioms Rank2Cert136.on_curve
#print axioms Rank2Cert136.indep
#print axioms Rank2Cert136.count
