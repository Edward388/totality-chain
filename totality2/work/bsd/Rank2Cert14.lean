/-
  bsd/Rank2Cert14.lean — T39 cycle 339 (goal G72): rank ≥ 2 for 8 of the 11 congruent curves in 3401–3600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert14
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (3409, (false, 63, 44, 52384479), (false, 3342367, 281, 492077180952)),
   (3434, (true, 243049, 8, 51166005), (true, 166617, 2, 67779459)),
   (3435, (true, 52441, 2, 11589461), (false, 240360135, 278, 1747272572325)),
   (3458, (false, 448574, 15, 425779424), (true, 796250, 1, 710509800)),
   (3554, (true, 2134178, 17, 2732970912), (false, 417698, 17, 606442656)),
   (3570, (true, 6069, 1, 382347), (true, 3630, 1, 39600)),
   (3594, (true, 6498, 1, 436392), (true, 11221068, 47, 26563261788)),
   (3595, (false, 1680907679, 1092, 161683936062319), (true, 13875625, 58, 25340485875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert14

#print axioms Rank2Cert14.on_curve
#print axioms Rank2Cert14.indep
#print axioms Rank2Cert14.count
