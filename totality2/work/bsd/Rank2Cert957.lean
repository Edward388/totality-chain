/-
  bsd/Rank2Cert957.lean — T39 cycle 2270 (goal G882): rank ≥ 2 for 2 of the 7 congruent curves in 192001–192200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert957
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (192010, (true, 4791150, 1, 10478777400), (true, 270536137690, 501, 138463367292686800)),
   (192090, (true, 681414, 1, 539679888), (true, 21578110, 7, 90196499800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert957

#print axioms Rank2Cert957.on_curve
#print axioms Rank2Cert957.indep
#print axioms Rank2Cert957.count
