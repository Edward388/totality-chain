/-
  bsd/Rank2Cert387.lean — T39 cycle 904 (goal G604): rank ≥ 2 for 2 of the 5 congruent curves in 78001–78200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert387
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (78090, (true, 86640, 1, 11046600), (false, 24046875, 187, 13390325038125)),
   (78195, (true, 28844400, 19, 31844720700), (false, 37838775, 22, 4666846275))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert387

#print axioms Rank2Cert387.on_curve
#print axioms Rank2Cert387.indep
#print axioms Rank2Cert387.count
