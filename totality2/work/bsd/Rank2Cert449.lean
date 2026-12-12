/-
  bsd/Rank2Cert449.lean — T39 cycle 1052 (goal G700): rank ≥ 2 for 1 of the 5 congruent curves in 90401–90600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert449
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (90465, (true, 268468225, 53, 1418997036700), (true, 512620311, 71, 5300755454484))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert449

#print axioms Rank2Cert449.on_curve
#print axioms Rank2Cert449.indep
#print axioms Rank2Cert449.count
