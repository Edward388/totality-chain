/-
  bsd/Rank2Cert849.lean — T39 cycle 2038 (goal G871): rank ≥ 2 for 3 of the 6 congruent curves in 170401–170600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert849
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (170409, (true, 11255344041, 1, 1194093025794720), (true, 1774611849, 31, 74438560472760)),
   (170555, (true, 172480, 1, 10672200), (false, 12896190720, 1427, 39413365299042000)),
   (170578, (true, 105262777855225, 24624, 200734589283808359565), (false, 11775019408, 5233, 506878562025357720))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert849

#print axioms Rank2Cert849.on_curve
#print axioms Rank2Cert849.indep
#print axioms Rank2Cert849.count
