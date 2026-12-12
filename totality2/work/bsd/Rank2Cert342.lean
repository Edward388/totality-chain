/-
  bsd/Rank2Cert342.lean — T39 cycle 769 (goal G480): rank ≥ 2 for 3 of the 6 congruent curves in 69001–69200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert342
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (69146, (false, 28322, 1, 10615752), (true, 73997, 1, 7168161)),
   (69179, (false, 5436299, 9, 3167746120), (false, 40326201344, 835, 5313989144445696)),
   (69186, (true, 5621850, 1, 13328644680), (true, 8836458982, 237, 746009727009976))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert342

#print axioms Rank2Cert342.on_curve
#print axioms Rank2Cert342.indep
#print axioms Rank2Cert342.count
