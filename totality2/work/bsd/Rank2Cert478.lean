/-
  bsd/Rank2Cert478.lean — T39 cycle 1116 (goal G733): rank ≥ 2 for 3 of the 9 congruent curves in 96201–96400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert478
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (96209, (true, 186543, 1, 69026832), (true, 1082717248369, 3247, 394041508430824800)),
   (96265, (false, 20449, 1, 13451724), (true, 834343225, 93, 1558865102300)),
   (96385, (false, 342065, 7, 2754975600), (true, 1204896910140625, 43309, 41350460442680261632500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert478

#print axioms Rank2Cert478.on_curve
#print axioms Rank2Cert478.indep
#print axioms Rank2Cert478.count
