/-
  bsd/Rank2Cert316.lean — T39 cycle 694 (goal G407): rank ≥ 2 for 3 of the 8 congruent curves in 63801–64000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert316
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (63826, (false, 6112350, 13, 21973011360), (false, 869434247, 534, 536046444773587)),
   (63865, (true, 714025, 3, 357958900), (false, 109805625, 77, 3797364820500)),
   (63921, (true, 75504, 1, 11042460), (true, 3713805481, 119, 219497526594620))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert316

#print axioms Rank2Cert316.on_curve
#print axioms Rank2Cert316.indep
#print axioms Rank2Cert316.count
