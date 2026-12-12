/-
  bsd/Rank2Cert1010.lean — T39 cycle 2376 (goal G887): rank ≥ 2 for 3 of the 10 congruent curves in 202601–202800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1010
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (202665, (true, 413340, 1, 231607350), (true, 62291319475225, 8729, 476287014494391642800)),
   (202730, (true, 413996, 1, 232251756), (true, 14897520, 7, 42851061000)),
   (202745, (true, 13461489, 8, 13148820663), (false, 5054388345, 641, 5911526618718000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1010

#print axioms Rank2Cert1010.on_curve
#print axioms Rank2Cert1010.indep
#print axioms Rank2Cert1010.count
