/-
  bsd/Rank2Cert625.lean — T39 cycle 1436 (goal G821): rank ≥ 2 for 5 of the 10 congruent curves in 125601–125800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert625
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (125643, (false, 544887, 22, 44886882915), (true, 3464157, 1, 6443332020)),
   (125665, (false, 10496, 1, 12829392), (true, 12860694025, 64, 1457298420680475)),
   (125690, (true, 176890, 1, 52348800), (false, 86490, 1, 26821200)),
   (125769, (true, 2379223, 3, 3227956732), (true, 4171888, 3, 8201526508)),
   (125795, (true, 169561722195, 1063, 38067006804283800), (true, 43833703225, 562, 3876328487439525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert625

#print axioms Rank2Cert625.on_curve
#print axioms Rank2Cert625.indep
#print axioms Rank2Cert625.count
