/-
  bsd/Rank2Cert224.lean — T39 cycle 589 (goal G303): rank ≥ 2 for 3 of the 6 congruent curves in 45401–45600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert224
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (45426, (false, 6226176, 943, 100794903501600), (true, 12404046273, 422, 1047254173122177)),
   (45474, (true, 4418557, 3, 9248039801), (true, 7693533, 13, 998523657)),
   (45539, (true, 3540177, 8, 3781169049), (true, 65440673, 28, 443658611313))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert224

#print axioms Rank2Cert224.on_curve
#print axioms Rank2Cert224.indep
#print axioms Rank2Cert224.count
