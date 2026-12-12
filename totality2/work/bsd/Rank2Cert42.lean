/-
  bsd/Rank2Cert42.lean — T39 cycle 382 (goal G103): rank ≥ 2 for 4 of the 7 congruent curves in 9001–9200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert42
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (9089, (true, 555025, 2, 412605585), (true, 59360938206025, 41634, 440950359010049701885)),
   (9121, (false, 4626783, 92, 165758689551), (true, 54302161, 71, 212893947120)),
   (9131, (true, 23092092, 49, 34852903674), (false, 83642927, 96, 84468083993)),
   (9170, (true, 12005, 1, 848925), (true, 54057150, 43, 377390983200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert42

#print axioms Rank2Cert42.on_curve
#print axioms Rank2Cert42.indep
#print axioms Rank2Cert42.count
