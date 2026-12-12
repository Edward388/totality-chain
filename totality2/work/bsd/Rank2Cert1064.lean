/-
  bsd/Rank2Cert1064.lean — T39 cycle 2484 (goal G892): rank ≥ 2 for 2 of the 9 congruent curves in 213401–213600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1064
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (213465, (false, 212415, 1, 9746100), (true, 114203775, 23, 182269224900)),
   (213514, (true, 319214, 1, 134069880), (false, 7524298, 7, 19939935504))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1064

#print axioms Rank2Cert1064.on_curve
#print axioms Rank2Cert1064.indep
#print axioms Rank2Cert1064.count
