/-
  bsd/Rank2Cert83.lean — T39 cycle 431 (goal G146): rank ≥ 2 for 4 of the 7 congruent curves in 17201–17400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert83
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (17227, (false, 476847, 8, 686449575), (true, 509427, 1, 363391260)),
   (17266, (false, 18818, 67, 10632320544), (true, 768337, 2, 670758201)),
   (17290, (true, 176890, 3, 35378000), (true, 854126, 1, 789212424)),
   (17355, (false, 298116, 5, 172119402), (true, 1235676, 1, 1373453874))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert83

#print axioms Rank2Cert83.on_curve
#print axioms Rank2Cert83.indep
#print axioms Rank2Cert83.count
