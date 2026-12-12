/-
  bsd/Rank2Cert6.lean — T39 cycle 328 (goal G63): rank ≥ 2 for 2 of the 3 congruent curves in 1801–2000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert6
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (1939, (true, 76729, 6, 8823835), (true, 125692, 3, 44130086)),
   (1995, (true, 2205, 1, 44100), (true, 23275, 1, 3537800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert6

#print axioms Rank2Cert6.on_curve
#print axioms Rank2Cert6.indep
#print axioms Rank2Cert6.count
