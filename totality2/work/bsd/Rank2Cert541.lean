/-
  bsd/Rank2Cert541.lean — T39 cycle 1254 (goal G781): rank ≥ 2 for 2 of the 5 congruent curves in 108801–109000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert541
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (108834, (true, 3661218, 1, 7002391968), (true, 89733633, 4, 849867238143)),
   (108915, (true, 20990207715, 197, 2978762931015300), (true, 7001448300625, 7788, 6137887694759806375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert541

#print axioms Rank2Cert541.on_curve
#print axioms Rank2Cert541.indep
#print axioms Rank2Cert541.count
