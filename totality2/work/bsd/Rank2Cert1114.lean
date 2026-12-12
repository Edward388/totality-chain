/-
  bsd/Rank2Cert1114.lean — T39 cycle 2584 (goal G897): rank ≥ 2 for 3 of the 6 congruent curves in 223401–223600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1114
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (223409, (false, 242064, 5, 2745348684), (true, 60087644762620817329, 15316280, 227824411506807738991410856983)),
   (223410, (false, 79350, 1, 58829400), (true, 33089009349, 7, 6019017746010093)),
   (223465, (true, 6506775, 1, 16587938400), (true, 413306266321, 963, 229895457965743544))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1114

#print axioms Rank2Cert1114.on_curve
#print axioms Rank2Cert1114.indep
#print axioms Rank2Cert1114.count
