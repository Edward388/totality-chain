/-
  bsd/Rank2Cert361.lean — T39 cycle 829 (goal G539): rank ≥ 2 for 2 of the 8 congruent curves in 72801–73000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert361
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (72802, (true, 11470409, 10, 30020296923), (false, 3189455442, 661, 1787352625764960)),
   (72930, (true, 1221025, 2, 1310159825), (true, 94380, 1, 18404100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert361

#print axioms Rank2Cert361.on_curve
#print axioms Rank2Cert361.indep
#print axioms Rank2Cert361.count
