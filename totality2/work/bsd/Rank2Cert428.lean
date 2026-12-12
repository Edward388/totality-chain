/-
  bsd/Rank2Cert428.lean — T39 cycle 1004 (goal G661): rank ≥ 2 for 2 of the 7 congruent curves in 86201–86400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert428
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (86305, (true, 3553225, 2, 6666142275), (true, 3039307576321, 4294, 4514282369515566681)),
   (86385, (false, 1115465, 11, 10976516200), (false, 18813860, 29, 304368214150))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert428

#print axioms Rank2Cert428.on_curve
#print axioms Rank2Cert428.indep
#print axioms Rank2Cert428.count
