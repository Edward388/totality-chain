/-
  bsd/Rank2Cert288.lean — T39 cycle 659 (goal G371): rank ≥ 2 for 5 of the 7 congruent curves in 58201–58400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert288
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (58242, (false, 5105168, 11, 10976763320), (false, 13468318608, 4393, 130432012708034520)),
   (58290, (true, 610566, 1, 474909336), (true, 14413725, 7, 53637150825)),
   (58355, (false, 17424, 1, 7351476), (true, 22515025, 2, 106828052175)),
   (58361, (false, 45968, 1, 7709364), (true, 2311606107097225, 116521, 104406689269417718604720)),
   (58377, (true, 18622263, 13, 68157482580), (true, 29723484025, 259, 5079808936530980))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert288

#print axioms Rank2Cert288.on_curve
#print axioms Rank2Cert288.indep
#print axioms Rank2Cert288.count
