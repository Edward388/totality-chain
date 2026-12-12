/-
  bsd/Rank2Cert494.lean — T39 cycle 1150 (goal G763): rank ≥ 2 for 2 of the 3 congruent curves in 99401–99600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert494
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (99426, (true, 33655993, 2, 195237523187), (true, 3385028761, 158, 133914222404765)),
   (99435, (false, 33286701, 31, 516782299068), (false, 41371589, 359, 82428427140416))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert494

#print axioms Rank2Cert494.on_curve
#print axioms Rank2Cert494.indep
#print axioms Rank2Cert494.count
