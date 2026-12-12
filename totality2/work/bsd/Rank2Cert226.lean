/-
  bsd/Rank2Cert226.lean — T39 cycle 591 (goal G305): rank ≥ 2 for 3 of the 6 congruent curves in 45801–46000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert226
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (45849, (true, 922983, 1, 885633552), (true, 4249167, 1, 8758513764)),
   (45866, (true, 167884, 1, 66171300), (true, 520182, 1, 373712976)),
   (45978, (true, 1664617, 6, 228027115), (true, 4414938025, 188, 272755728391445))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert226

#print axioms Rank2Cert226.on_curve
#print axioms Rank2Cert226.indep
#print axioms Rank2Cert226.count
