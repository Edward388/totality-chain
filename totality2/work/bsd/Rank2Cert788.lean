/-
  bsd/Rank2Cert788.lean — T39 cycle 1890 (goal G856): rank ≥ 2 for 2 of the 9 congruent curves in 158201–158400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert788
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (158249, (true, 4053609, 5, 1778183148), (true, 422333681, 40, 6946530593079)),
   (158385, (true, 1252815, 1, 1391014800), (true, 13229601550200025, 42081, 1521326843045403198209900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert788

#print axioms Rank2Cert788.on_curve
#print axioms Rank2Cert788.indep
#print axioms Rank2Cert788.count
