/-
  bsd/Rank2Cert52.lean — T39 cycle 393 (goal G113): rank ≥ 2 for 3 of the 6 congruent curves in 11001–11200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert52
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (11010, (false, 126150, 7, 186301800), (false, 8704890, 91, 267770813400)),
   (11186, (true, 13778, 1, 944208), (false, 442223, 12, 1030010311)),
   (11193, (true, 284089, 5, 26136188), (true, 3393975, 7, 6170453640))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert52

#print axioms Rank2Cert52.on_curve
#print axioms Rank2Cert52.indep
#print axioms Rank2Cert52.count
