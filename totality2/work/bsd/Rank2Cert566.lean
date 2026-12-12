/-
  bsd/Rank2Cert566.lean — T39 cycle 1308 (goal G784): rank ≥ 2 for 2 of the 10 congruent curves in 113801–114000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert566
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (113849, (true, 1221025, 3, 733817240), (true, 63315835615157161, 633895, 11014497394016658210968784)),
   (113945, (true, 230082415745, 332, 110198869225269825), (true, 3998787775368961, 117107, 232760228127918804387216))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert566

#print axioms Rank2Cert566.on_curve
#print axioms Rank2Cert566.indep
#print axioms Rank2Cert566.count
