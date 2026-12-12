/-
  bsd/Rank2Cert786.lean — T39 cycle 1846 (goal G855): rank ≥ 2 for 3 of the 10 congruent curves in 157801–158000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert786
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (157809, (false, 6959504, 55, 1259215710956), (true, 39581827205281, 2071, 248989052483043638120)),
   (157890, (true, 14578510, 3, 55398338000), (false, 95666490, 133, 27301273223400)),
   (157929, (true, 266603367, 7, 4351263813504), (true, 1112188683357049, 11930, 37083353221386726441157))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert786

#print axioms Rank2Cert786.on_curve
#print axioms Rank2Cert786.indep
#print axioms Rank2Cert786.count
