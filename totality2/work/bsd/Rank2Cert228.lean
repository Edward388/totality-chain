/-
  bsd/Rank2Cert228.lean — T39 cycle 593 (goal G307): rank ≥ 2 for 2 of the 4 congruent curves in 46201–46400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert228
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (46274, (false, 28224, 1, 6160560), (true, 46818, 1, 1539792)),
   (46330, (true, 19690209, 16, 69743373777), (true, 8686365370, 207, 788149036577600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert228

#print axioms Rank2Cert228.on_curve
#print axioms Rank2Cert228.indep
#print axioms Rank2Cert228.count
