/-
  bsd/Rank2Cert984.lean — T39 cycle 2324 (goal G884): rank ≥ 2 for 2 of the 7 congruent curves in 197401–197600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert984
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (197491, (true, 371805813, 1, 7169257873212), (true, 986368771921, 334, 979378605002454735)),
   (197554, (true, 3171961, 4, 472134195), (true, 1806448, 1, 2413378968))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert984

#print axioms Rank2Cert984.on_curve
#print axioms Rank2Cert984.indep
#print axioms Rank2Cert984.count
