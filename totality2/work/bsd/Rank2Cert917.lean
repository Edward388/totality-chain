/-
  bsd/Rank2Cert917.lean — T39 cycle 2184 (goal G878): rank ≥ 2 for 2 of the 10 congruent curves in 184001–184200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert917
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (184002, (true, 2839225, 2, 4620554765), (true, 198198, 1, 32792760)),
   (184145, (false, 184041, 1, 2654652), (true, 834286772449, 1165, 727035189675943668))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert917

#print axioms Rank2Cert917.on_curve
#print axioms Rank2Cert917.indep
#print axioms Rank2Cert917.count
