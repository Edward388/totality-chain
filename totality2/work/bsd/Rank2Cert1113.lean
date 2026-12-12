/-
  bsd/Rank2Cert1113.lean — T39 cycle 2582 (goal G897): rank ≥ 2 for 2 of the 8 congruent curves in 223201–223400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1113
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (223307, (false, 38475, 1, 43146720), (true, 1391868, 1, 1620818970)),
   (223355, (false, 31527155, 81, 8226357485500), (true, 251908629025, 202, 126351427678507575))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1113

#print axioms Rank2Cert1113.on_curve
#print axioms Rank2Cert1113.indep
#print axioms Rank2Cert1113.count
