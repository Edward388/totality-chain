/-
  bsd/Rank2Cert776.lean — T39 cycle 1744 (goal G851): rank ≥ 2 for 3 of the 9 congruent curves in 155801–156000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert776
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (155930, (false, 19220, 1569, 53217229057300), (false, 1984279, 10, 21786418731)),
   (155946, (false, 13254, 5, 448833456), (false, 372287, 4, 1505373857)),
   (155955, (true, 1974025, 2, 2631375325), (true, 426417600, 31, 8243678003400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert776

#print axioms Rank2Cert776.on_curve
#print axioms Rank2Cert776.indep
#print axioms Rank2Cert776.count
