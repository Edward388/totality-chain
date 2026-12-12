/-
  bsd/Rank2Cert157.lean — T39 cycle 512 (goal G228): rank ≥ 2 for 3 of the 7 congruent curves in 32001–32200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert157
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (32010, (true, 35574, 1, 2927232), (true, 4201164, 5, 8453353788)),
   (32097, (true, 93799225, 46, 626578445285), (false, 1238375775, 367, 145757471310360)),
   (32154, (true, 977202, 1, 965475576), (false, 561055583, 156, 12920009662351))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert157

#print axioms Rank2Cert157.on_curve
#print axioms Rank2Cert157.indep
#print axioms Rank2Cert157.count
