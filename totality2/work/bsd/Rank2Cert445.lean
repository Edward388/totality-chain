/-
  bsd/Rank2Cert445.lean — T39 cycle 1044 (goal G691): rank ≥ 2 for 3 of the 5 congruent curves in 89601–89800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert445
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (89609, (true, 420473, 2, 142540347), (true, 73956353, 8, 634093817343)),
   (89635, (false, 12740, 27, 7375472650), (false, 10714340, 11, 5511419550)),
   (89754, (true, 146202, 1, 44128224), (true, 6456137237449, 6412, 13460667052426638085))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert445

#print axioms Rank2Cert445.on_curve
#print axioms Rank2Cert445.indep
#print axioms Rank2Cert445.count
