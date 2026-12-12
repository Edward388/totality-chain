/-
  bsd/Rank2Cert1058.lean — T39 cycle 2472 (goal G892): rank ≥ 2 for 2 of the 8 congruent curves in 212201–212400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1058
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (212257, (true, 279775, 1, 96407520), (true, 646649181025, 1057, 483770533610015520)),
   (212361, (true, 26073756, 11, 22590586170), (true, 4298600986856089, 54682, 278740380783802457937205))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1058

#print axioms Rank2Cert1058.on_curve
#print axioms Rank2Cert1058.indep
#print axioms Rank2Cert1058.count
