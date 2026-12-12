/-
  bsd/Rank2Cert1027.lean — T39 cycle 2410 (goal G889): rank ≥ 2 for 2 of the 4 congruent curves in 206001–206200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1027
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (206074, (true, 601426, 1, 438181800), (false, 32868803, 1723, 3507403245793161)),
   (206185, (false, 71579735, 31, 1563182319600), (true, 284452622281, 753, 138304729358438896))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1027

#print axioms Rank2Cert1027.on_curve
#print axioms Rank2Cert1027.indep
#print axioms Rank2Cert1027.count
