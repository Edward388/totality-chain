/-
  bsd/Rank2Cert483.lean — T39 cycle 1126 (goal G743): rank ≥ 2 for 4 of the 7 congruent curves in 97201–97400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert483
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (97251, (true, 3882417, 2, 7611359679), (false, 610368, 37, 104013291096)),
   (97305, (true, 7211100, 1, 19362558150), (true, 30823069225, 553, 1411063630589600)),
   (97331, (true, 17802319068, 427, 188346376833042), (true, 237567533281, 618, 114366237707668375)),
   (97370, (false, 343850, 3, 472659200), (false, 34418475, 29, 435919499925))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert483

#print axioms Rank2Cert483.on_curve
#print axioms Rank2Cert483.indep
#print axioms Rank2Cert483.count
