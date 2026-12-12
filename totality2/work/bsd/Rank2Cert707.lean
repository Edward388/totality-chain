/-
  bsd/Rank2Cert707.lean — T39 cycle 1606 (goal G843): rank ≥ 2 for 1 of the 8 congruent curves in 142001–142200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert707
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (142105, (true, 19139980345, 74, 2645775547064475), (true, 128661584582281, 26877, 879803223592981155004))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert707

#print axioms Rank2Cert707.on_curve
#print axioms Rank2Cert707.indep
#print axioms Rank2Cert707.count
