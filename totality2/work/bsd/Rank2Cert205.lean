/-
  bsd/Rank2Cert205.lean — T39 cycle 567 (goal G281): rank ≥ 2 for 2 of the 6 congruent curves in 41601–41800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert205
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (41665, (false, 27225, 1, 5204100), (true, 43433304265, 189, 9046470683364400)),
   (41689, (true, 944517289, 7, 29027781953640), (false, 13650867023, 924, 3840577933875479))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert205

#print axioms Rank2Cert205.on_curve
#print axioms Rank2Cert205.indep
#print axioms Rank2Cert205.count
