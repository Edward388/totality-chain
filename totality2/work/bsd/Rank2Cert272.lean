/-
  bsd/Rank2Cert272.lean — T39 cycle 642 (goal G354): rank ≥ 2 for 1 of the 4 congruent curves in 55001–55200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert272
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (55139, (false, 100071727, 128, 8981596009113), (true, 125150072241997377481, 14750198, 1393612924649838214138816182525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert272

#print axioms Rank2Cert272.on_curve
#print axioms Rank2Cert272.indep
#print axioms Rank2Cert272.count
