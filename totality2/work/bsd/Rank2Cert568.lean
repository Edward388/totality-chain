/-
  bsd/Rank2Cert568.lean — T39 cycle 1314 (goal G786): rank ≥ 2 for 3 of the 9 congruent curves in 114201–114400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert568
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (114226, (true, 118098, 1, 10307088), (false, 3495824, 7, 8172685800)),
   (114289, (false, 11005067407, 598, 4129132242020703), (true, 30165089761, 99, 5235489545716900)),
   (114330, (true, 21726030, 13, 46304782200), (true, 63590346, 13, 483117055344))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert568

#print axioms Rank2Cert568.on_curve
#print axioms Rank2Cert568.indep
#print axioms Rank2Cert568.count
