/-
  bsd/Rank2Cert1123.lean — T39 cycle 2602 (goal G898): rank ≥ 2 for 2 of the 5 congruent curves in 225201–225400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1123
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (225321, (false, 494818368, 173, 149604448116024), (true, 34284369, 8, 182123465895)),
   (225331, (false, 5862267071, 180, 333164401960033), (true, 310040716969, 470, 170395362614781453))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1123

#print axioms Rank2Cert1123.on_curve
#print axioms Rank2Cert1123.indep
#print axioms Rank2Cert1123.count
