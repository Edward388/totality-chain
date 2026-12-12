/-
  bsd/Rank2Cert385.lean — T39 cycle 898 (goal G601): rank ≥ 2 for 4 of the 7 congruent curves in 77601–77800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert385
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (77610, (true, 610090, 1, 472659200), (true, 98844096, 35, 268880652144)),
   (77649, (true, 819025, 2, 685851535), (true, 141858288, 41, 661669356348)),
   (77770, (true, 714070, 1, 599818800), (true, 295853726, 13, 5083778205576)),
   (77794, (false, 15842, 1, 9586368), (true, 7871958290539249, 274348, 466819268650114421286345))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert385

#print axioms Rank2Cert385.on_curve
#print axioms Rank2Cert385.indep
#print axioms Rank2Cert385.count
