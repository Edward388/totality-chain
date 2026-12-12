/-
  bsd/Rank2Cert310.lean — T39 cycle 683 (goal G395): rank ≥ 2 for 5 of the 8 congruent curves in 62601–62800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert310
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (62601, (true, 118754097, 29, 1159990019496), (true, 67859484, 29, 352699668090)),
   (62634, (true, 63948, 1, 3261348), (true, 185328, 1, 75088728)),
   (62641, (true, 2866249, 6, 2995230205), (true, 94697137441, 318, 29075785340130935)),
   (62665, (true, 1452025, 3, 1612314100), (true, 21347776, 3, 98600097176)),
   (62785, (true, 187489, 1, 76495512), (true, 7205739103890625, 314687, 309175892646425485620000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert310

#print axioms Rank2Cert310.on_curve
#print axioms Rank2Cert310.indep
#print axioms Rank2Cert310.count
