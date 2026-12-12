/-
  bsd/Rank2Cert323.lean — T39 cycle 708 (goal G421): rank ≥ 2 for 1 of the 6 congruent curves in 65201–65400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert323
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (65305, (true, 18855958489, 303, 2454865863859288), (true, 929736262732305625, 3543792, 422278879401884859335099875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert323

#print axioms Rank2Cert323.on_curve
#print axioms Rank2Cert323.indep
#print axioms Rank2Cert323.count
