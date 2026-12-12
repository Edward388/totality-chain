/-
  bsd/Rank2Cert986.lean — T39 cycle 2328 (goal G884): rank ≥ 2 for 3 of the 7 congruent curves in 197801–198000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert986
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (197866, (false, 1143, 2, 26758011), (true, 1684178750, 77, 49590413722200)),
   (197970, (true, 534645, 1, 363141675), (false, 7941295991, 322, 1686740614170373)),
   (197985, (true, 198025, 1, 1771100), (true, 6033866570449, 5405, 4221565933079897668))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert986

#print axioms Rank2Cert986.on_curve
#print axioms Rank2Cert986.indep
#print axioms Rank2Cert986.count
