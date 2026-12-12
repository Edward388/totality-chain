/-
  bsd/Rank2Cert352.lean — T39 cycle 799 (goal G511): rank ≥ 2 for 2 of the 6 congruent curves in 71001–71200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert352
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (71026, (true, 40025650, 9, 250596130960), (false, 68850, 1, 4577760)),
   (71043, (true, 154275, 1, 53788680), (false, 1906857071, 180, 56298123904967))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert352

#print axioms Rank2Cert352.on_curve
#print axioms Rank2Cert352.indep
#print axioms Rank2Cert352.count
