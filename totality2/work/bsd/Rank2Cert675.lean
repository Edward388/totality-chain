/-
  bsd/Rank2Cert675.lean — T39 cycle 1542 (goal G839): rank ≥ 2 for 4 of the 7 congruent curves in 135601–135800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert675
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (135609, (false, 1127756352, 709, 2288912465092968), (false, 574248848, 69, 7071548411116)),
   (135705, (true, 2247225, 2, 3269002725), (true, 45757671634964041, 191226, 9730313358927976283982211)),
   (135713, (true, 9228484225, 79, 882792597543360), (true, 58190839096625928289, 15935775, 357668048454756497908494721712)),
   (135785, (false, 1219985, 3, 78720200), (true, 73839649, 23, 147014852868))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert675

#print axioms Rank2Cert675.on_curve
#print axioms Rank2Cert675.indep
#print axioms Rank2Cert675.count
