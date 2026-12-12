/-
  bsd/Rank2Cert506.lean — T39 cycle 1176 (goal G767): rank ≥ 2 for 1 of the 3 congruent curves in 101801–102000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert506
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (101993, (true, 4349648107561, 1115, 9067687996549517316), (true, 84113877072405625, 329133, 24183664414754370137836300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert506

#print axioms Rank2Cert506.on_curve
#print axioms Rank2Cert506.indep
#print axioms Rank2Cert506.count
