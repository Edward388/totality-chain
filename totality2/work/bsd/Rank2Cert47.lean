/-
  bsd/Rank2Cert47.lean — T39 cycle 387 (goal G108): rank ≥ 2 for 6 of the 9 congruent curves in 10001–10200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert47
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (10001, (true, 1370137, 3, 1600320016), (true, 4862691289, 308, 332573548550685)),
   (10010, (true, 59290, 1, 14229600), (true, 10206, 1, 201096)),
   (10059, (true, 1217307, 11, 22312836), (true, 3608668, 1, 6855177518)),
   (10074, (true, 95922, 1, 29543976), (true, 13248, 1, 990288)),
   (10145, (false, 900, 1, 303150), (true, 285783927471025, 111302, 4338980904473987858175)),
   (10146, (true, 526338, 7, 125385408), (true, 451497, 4, 283088619))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert47

#print axioms Rank2Cert47.on_curve
#print axioms Rank2Cert47.indep
#print axioms Rank2Cert47.count
