/-
  bsd/Rank2Cert35.lean — T39 cycle 375 (goal G96): rank ≥ 2 for 7 of the 13 congruent curves in 7601–7800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert35
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (7602, (false, 30211454, 115, 527057550656), (true, 1375962, 13, 577904040)),
   (7611, (true, 271803, 1, 141648192), (true, 149683, 3, 51490952)),
   (7689, (false, 480249, 25, 3313626624), (true, 11913, 1, 993168)),
   (7707, (false, 507, 1, 173160), (true, 158203612, 103, 1703509638670)),
   (7769, (true, 208849, 5, 35086632), (false, 31433, 23, 728619864)),
   (7779, (true, 340707, 1, 198819216), (false, 6627, 1, 331632)),
   (7795, (true, 453005, 1, 304852800), (true, 8812378159225, 31882, 11450736068792420475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert35

#print axioms Rank2Cert35.on_curve
#print axioms Rank2Cert35.indep
#print axioms Rank2Cert35.count
