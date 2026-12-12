/-
  bsd/Rank2Cert325.lean — T39 cycle 714 (goal G427): rank ≥ 2 for 3 of the 6 congruent curves in 65601–65800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert325
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (65641, (true, 3147322201, 119, 168691409663400), (true, 455110755555625, 19992, 9692880287333009410475)),
   (65705, (true, 339708294025, 299, 197967677953850700), (true, 6600435148504752025, 3698344, 16799464051199869941299979075)),
   (65778, (true, 481650, 1, 331138080), (true, 2364536667025, 1012, 3634483916216399545))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert325

#print axioms Rank2Cert325.on_curve
#print axioms Rank2Cert325.indep
#print axioms Rank2Cert325.count
