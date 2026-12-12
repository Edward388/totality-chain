/-
  bsd/Rank2Cert28.lean — T39 cycle 366 (goal G89): rank ≥ 2 for 6 of the 8 congruent curves in 6201–6400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert28
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (6251, (true, 3895612, 9, 7623665686), (false, 1067211, 17, 1505803200)),
   (6290, (true, 855625, 2, 791110875), (true, 601426, 9, 247841776)),
   (6305, (true, 9409, 1, 677448), (true, 195447809470225, 19239, 2732217378455758684400)),
   (6346, (true, 6498, 1, 112632), (true, 1468396, 1, 1779347340)),
   (6355, (true, 8405, 1, 504300), (true, 49600, 1, 10955400)),
   (6386, (false, 19375, 16, 227540775), (false, 23297678, 1287, 51055351890704))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert28

#print axioms Rank2Cert28.on_curve
#print axioms Rank2Cert28.indep
#print axioms Rank2Cert28.count
