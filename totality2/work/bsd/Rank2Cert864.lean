/-
  bsd/Rank2Cert864.lean — T39 cycle 2068 (goal G872): rank ≥ 2 for 2 of the 6 congruent curves in 173401–173600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert864
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (173530, (false, 104358870, 67, 7885988695200), (true, 4650604, 5, 3613519308)),
   (173545, (true, 98747105, 23, 361414404300), (true, 2416291687883779225, 3124692, 2677675241144800680698462275))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert864

#print axioms Rank2Cert864.on_curve
#print axioms Rank2Cert864.indep
#print axioms Rank2Cert864.count
