/-
  bsd/Rank2Cert1016.lean — T39 cycle 2388 (goal G887): rank ≥ 2 for 2 of the 9 congruent curves in 203801–204000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1016
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (203835, (true, 5177409, 2, 11633638023), (false, 11854815, 2956, 6132464003192625)),
   (203962, (false, 220280103, 34, 1247855004285), (false, 71257922, 113, 21976579917720))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1016

#print axioms Rank2Cert1016.on_curve
#print axioms Rank2Cert1016.indep
#print axioms Rank2Cert1016.count
