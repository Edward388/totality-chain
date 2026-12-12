/-
  bsd/Rank2Cert65.lean — T39 cycle 408 (goal G126): rank ≥ 2 for 6 of the 8 congruent curves in 13601–13800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert65
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (13601, (true, 125692, 3, 10118206), (true, 6800146228681, 21950, 4737307130346720579)),
   (13706, (true, 2371842, 7, 3503330424), (true, 21142, 1, 2340624)),
   (13715, (true, 62465, 2, 7465575), (true, 363348597507025, 104636, 6306912490110424335975)),
   (13746, (true, 37446, 1, 6740280), (false, 8686602, 61, 148561364952)),
   (13785, (false, 257415, 17, 2017033200), (true, 65691025, 41, 498199923100)),
   (13795, (true, 19845, 1, 2009700), (true, 51005, 1, 11089800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert65

#print axioms Rank2Cert65.on_curve
#print axioms Rank2Cert65.indep
#print axioms Rank2Cert65.count
