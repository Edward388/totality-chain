/-
  bsd/Rank2Cert208.lean — T39 cycle 570 (goal G284): rank ≥ 2 for 5 of the 8 congruent curves in 42201–42400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert208
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (42211, (true, 45253, 1, 3469908), (true, 17034017, 2, 70299830601)),
   (42218, (true, 11265100, 9, 36025467940), (false, 2019798, 367, 8081346451200)),
   (42315, (true, 53235, 1, 7452900), (true, 562185, 2, 401962275)),
   (42330, (true, 234226, 1, 111491576), (false, 301300095, 212, 32606464831425)),
   (42347, (true, 137853, 1, 48708060), (true, 3339053, 7, 4780300020))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert208

#print axioms Rank2Cert208.on_curve
#print axioms Rank2Cert208.indep
#print axioms Rank2Cert208.count
