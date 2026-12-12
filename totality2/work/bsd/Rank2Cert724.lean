/-
  bsd/Rank2Cert724.lean — T39 cycle 1640 (goal G844): rank ≥ 2 for 3 of the 6 congruent curves in 145401–145600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert724
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (145410, (true, 171610, 1, 37754200), (false, 8003840, 9, 24445959200)),
   (145435, (true, 721458665, 4, 19378266388875), (true, 36920510250625, 14476, 126628116841789538625)),
   (145515, (true, 329725, 1, 169898300), (true, 14521525, 1, 55334569400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert724

#print axioms Rank2Cert724.on_curve
#print axioms Rank2Cert724.indep
#print axioms Rank2Cert724.count
