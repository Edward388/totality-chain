/-
  bsd/Rank2Cert1043.lean — T39 cycle 2442 (goal G890): rank ≥ 2 for 2 of the 7 congruent curves in 209201–209400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1043
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (209345, (false, 202500, 1, 23892750), (true, 4390625, 2, 9031164375)),
   (209355, (true, 215475, 1, 23669100), (true, 17338591360927225, 268736, 1117541309610725471680525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1043

#print axioms Rank2Cert1043.on_curve
#print axioms Rank2Cert1043.indep
#print axioms Rank2Cert1043.count
