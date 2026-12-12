/-
  bsd/Rank2Cert454.lean — T39 cycle 1062 (goal G705): rank ≥ 2 for 3 of the 8 congruent curves in 91401–91600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert454
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (91403, (false, 153295471, 80, 6989667008583), (true, 48593795355625, 23002, 33146480001295686675)),
   (91531, (true, 2440251, 5, 1324242876), (true, 1668541866188521, 102440, 55730357510128656510069)),
   (91546, (true, 1789333, 3, 2124681013), (false, 2756581343, 828, 3292048026025039))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert454

#print axioms Rank2Cert454.on_curve
#print axioms Rank2Cert454.indep
#print axioms Rank2Cert454.count
