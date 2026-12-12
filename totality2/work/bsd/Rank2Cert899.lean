/-
  bsd/Rank2Cert899.lean — T39 cycle 2146 (goal G876): rank ≥ 2 for 2 of the 6 congruent curves in 180401–180600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert899
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (180435, (true, 9172860, 7, 7401688650), (false, 855200835, 131, 87029734065300)),
   (180570, (true, 167207820, 17, 2054148068700), (false, 315122430, 2819, 25472724452443800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert899

#print axioms Rank2Cert899.on_curve
#print axioms Rank2Cert899.indep
#print axioms Rank2Cert899.count
