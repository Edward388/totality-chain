/-
  bsd/Rank2Cert897.lean — T39 cycle 2142 (goal G876): rank ≥ 2 for 2 of the 6 congruent curves in 180001–180200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert897
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (180057, (false, 436357823, 56, 7486122302945), (true, 1974991548529129, 35955, 87158625235851798094492)),
   (180115, (true, 2254421, 1, 3374131644), (true, 5422736570329, 434, 12627554799400341333))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert897

#print axioms Rank2Cert897.on_curve
#print axioms Rank2Cert897.indep
#print axioms Rank2Cert897.count
