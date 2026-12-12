/-
  bsd/Rank2Cert689.lean — T39 cycle 1570 (goal G841): rank ≥ 2 for 2 of the 10 congruent curves in 138401–138600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert689
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (138539, (false, 96100, 1, 30934590), (false, 93775, 4, 678182505)),
   (138570, (false, 16434150, 11, 13475804400), (true, 81944893770, 583, 19195884406530000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert689

#print axioms Rank2Cert689.on_curve
#print axioms Rank2Cert689.indep
#print axioms Rank2Cert689.count
