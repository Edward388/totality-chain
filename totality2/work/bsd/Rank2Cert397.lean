/-
  bsd/Rank2Cert397.lean — T39 cycle 930 (goal G619): rank ≥ 2 for 3 of the 5 congruent curves in 80001–80200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert397
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (80065, (false, 623365775, 93, 7529478872300), (false, 789055871, 132, 32316632615233)),
   (80178, (true, 2025366, 5, 413174664), (false, 7399406, 15, 44754457328)),
   (80179, (true, 1435933, 3, 1487626588), (true, 10183840411369, 2706, 32444752384888971155))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert397

#print axioms Rank2Cert397.on_curve
#print axioms Rank2Cert397.indep
#print axioms Rank2Cert397.count
