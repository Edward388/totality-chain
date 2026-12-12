/-
  bsd/Rank2Cert1011.lean — T39 cycle 2378 (goal G887): rank ≥ 2 for 2 of the 2 congruent curves in 202801–203000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1011
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (202865, (true, 211185, 1, 26972400), (true, 109392255025, 453, 33458631668368100)),
   (202946, (true, 110037634, 15, 1050203582848), (true, 331632, 1, 151042584))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1011

#print axioms Rank2Cert1011.on_curve
#print axioms Rank2Cert1011.indep
#print axioms Rank2Cert1011.count
