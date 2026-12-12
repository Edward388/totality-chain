/-
  bsd/Rank2Cert1001.lean — T39 cycle 2358 (goal G886): rank ≥ 2 for 3 of the 9 congruent curves in 200801–201000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1001
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (200914, (true, 3878386, 1, 7627689840), (true, 739878060754, 1665, 418920928950788992)),
   (200946, (true, 3996697, 2, 7826841379), (true, 75350799001, 484, 16151051546483005)),
   (200954, (true, 2024998, 1, 2867397168), (false, 3661696350, 557, 3766152265370040))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1001

#print axioms Rank2Cert1001.on_curve
#print axioms Rank2Cert1001.indep
#print axioms Rank2Cert1001.count
