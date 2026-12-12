/-
  bsd/Rank2Cert1050.lean — T39 cycle 2456 (goal G891): rank ≥ 2 for 2 of the 5 congruent curves in 210601–210800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1050
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (210714, (true, 8799126, 5, 20906723376), (false, 960596, 5, 5076454292)),
   (210795, (true, 1378416, 1, 1599307164), (true, 25759149, 5, 127971452232))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1050

#print axioms Rank2Cert1050.on_curve
#print axioms Rank2Cert1050.indep
#print axioms Rank2Cert1050.count
