/-
  bsd/Rank2Cert503.lean — T39 cycle 1170 (goal G767): rank ≥ 2 for 4 of the 10 congruent curves in 101201–101400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert503
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (101235, (true, 13396765, 7, 45549001000), (true, 163841664004225, 17582, 2058573160456089556825)),
   (101346, (false, 30926, 5, 445529168), (true, 8864982, 1, 26392978584)),
   (101361, (true, 90920817, 28, 421236145161), (true, 380872888201, 122, 235053478072472995)),
   (101371, (true, 10907217, 4, 35621758809), (true, 210798369, 40, 1954892162097))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert503

#print axioms Rank2Cert503.on_curve
#print axioms Rank2Cert503.indep
#print axioms Rank2Cert503.count
