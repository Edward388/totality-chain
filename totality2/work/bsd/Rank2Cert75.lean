/-
  bsd/Rank2Cert75.lean — T39 cycle 423 (goal G138): rank ≥ 2 for 7 of the 14 congruent curves in 15601–15800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert75
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (15626, (false, 2433600, 17, 5934374160), (true, 595799594, 191, 4229014642320)),
   (15635, (false, 501264, 29, 9302749716), (true, 43130475, 41, 224588202300)),
   (15665, (false, 7744, 1, 1198296), (true, 15471628225, 813, 1429964063879300)),
   (15738, (true, 22188, 1, 2329740), (true, 292746150, 121, 3089586697920)),
   (15753, (true, 69707025, 8, 581928186105), (true, 817841314305625, 217607, 9588831920324957274200)),
   (15771, (false, 11163, 1, 1177056), (true, 15792028, 31, 17631799262)),
   (15785, (false, 1713481, 157, 509306625828), (true, 243089, 1, 119599788))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert75

#print axioms Rank2Cert75.on_curve
#print axioms Rank2Cert75.indep
#print axioms Rank2Cert75.count
