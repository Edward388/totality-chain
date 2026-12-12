/-
  bsd/Rank2Cert693.lean — T39 cycle 1578 (goal G841): rank ≥ 2 for 3 of the 6 congruent curves in 139201–139400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert693
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (139305, (true, 2063604075625, 3473, 1720949120881289000), (true, 31287211495, 293, 5113898290600300)),
   (139314, (true, 1064757, 1, 1089246411), (false, 115184244, 55, 4350677983596)),
   (139370, (true, 819025, 2, 543013575), (false, 36354873555, 1601, 67759879929767025))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert693

#print axioms Rank2Cert693.on_curve
#print axioms Rank2Cert693.indep
#print axioms Rank2Cert693.count
