/-
  bsd/Rank2Cert466.lean — T39 cycle 1088 (goal G719): rank ≥ 2 for 2 of the 7 congruent curves in 93801–94000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert466
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (93930, (false, 1245456, 5, 2221685928), (true, 144150, 1, 41515200)),
   (93995, (true, 945169248396025, 56278, 27578886697102429398075), (true, 7044124721929, 5846, 16638443120111852067))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert466

#print axioms Rank2Cert466.on_curve
#print axioms Rank2Cert466.indep
#print axioms Rank2Cert466.count
