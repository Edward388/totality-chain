/-
  bsd/Rank2Cert1121.lean — T39 cycle 2598 (goal G898): rank ≥ 2 for 2 of the 4 congruent curves in 224801–225000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1121
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (224913, (true, 284589916, 5, 4800035818214), (true, 528166496378406943369, 1813070, 12138243562649340365491343509597)),
   (224985, (true, 1809025, 1, 2414248100), (true, 13609200574225, 7712, 9155999773824018425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1121

#print axioms Rank2Cert1121.on_curve
#print axioms Rank2Cert1121.indep
#print axioms Rank2Cert1121.count
