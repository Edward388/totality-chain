/-
  bsd/Rank2Cert777.lean — T39 cycle 1786 (goal G855): rank ≥ 2 for 3 of the 5 congruent curves in 156001–156200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert777
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (156026, (true, 2441897, 2, 3689113611), (true, 1168589106169, 512, 1262486006536592115)),
   (156145, (false, 11587455, 14, 96422646375), (false, 68622895, 49, 3053196630000)),
   (156170, (true, 196630, 1, 52978800), (true, 47470689, 16, 176346965487))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert777

#print axioms Rank2Cert777.on_curve
#print axioms Rank2Cert777.indep
#print axioms Rank2Cert777.count
