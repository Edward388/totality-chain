/-
  bsd/Rank2Cert569.lean — T39 cycle 1322 (goal G786): rank ≥ 2 for 2 of the 7 congruent curves in 114401–114600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert569
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (114483, (false, 9463773, 59, 1225616750820), (false, 64338483, 49, 2143549302840)),
   (114530, (true, 8991970, 7, 21067878000), (false, 25975170, 23, 278965190400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert569

#print axioms Rank2Cert569.on_curve
#print axioms Rank2Cert569.indep
#print axioms Rank2Cert569.count
