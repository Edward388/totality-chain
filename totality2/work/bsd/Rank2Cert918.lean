/-
  bsd/Rank2Cert918.lean — T39 cycle 2186 (goal G878): rank ≥ 2 for 2 of the 6 congruent curves in 184201–184400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert918
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (184314, (true, 2956113, 4, 351777447), (true, 26323789281, 202, 4092913258242255)),
   (184345, (true, 133617281, 4, 1544145101121), (true, 234973695145, 807, 97912319151462200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert918

#print axioms Rank2Cert918.on_curve
#print axioms Rank2Cert918.indep
#print axioms Rank2Cert918.count
