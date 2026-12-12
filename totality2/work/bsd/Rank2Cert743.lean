/-
  bsd/Rank2Cert743.lean — T39 cycle 1678 (goal G846): rank ≥ 2 for 2 of the 6 congruent curves in 149201–149400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert743
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (149226, (true, 917301, 1, 866849445), (false, 2101659, 5, 4468489389)),
   (149370, (true, 34325226, 5, 199910116224), (false, 41070, 1, 29104200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert743

#print axioms Rank2Cert743.on_curve
#print axioms Rank2Cert743.indep
#print axioms Rank2Cert743.count
