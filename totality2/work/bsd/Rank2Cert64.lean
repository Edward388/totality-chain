/-
  bsd/Rank2Cert64.lean — T39 cycle 407 (goal G125): rank ≥ 2 for 6 of the 10 congruent curves in 13401–13600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert64
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (13442, (false, 5655078, 47, 69319656120), (true, 12922650, 17, 44305736280)),
   (13515, (true, 811801, 2, 729809099), (true, 17340, 1, 1430550)),
   (13546, (true, 18954, 1, 1825200), (true, 899541136656030625, 973346, 853075246911139578204540975)),
   (13561, (false, 1705775, 12, 1241573095), (true, 578788374436441, 132641, 12686405854280310832680)),
   (13585, (true, 284089, 1, 151246212), (true, 2839265, 14, 1660970025)),
   (13593, (false, 1071225, 29, 11779761420), (false, 164825567, 284, 13915538875855))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert64

#print axioms Rank2Cert64.on_curve
#print axioms Rank2Cert64.indep
#print axioms Rank2Cert64.count
