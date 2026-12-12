/-
  bsd/Rank2Cert285.lean — T39 cycle 655 (goal G367): rank ≥ 2 for 2 of the 4 congruent curves in 57601–57800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert285
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (57715, (true, 235225, 2, 21875925), (true, 2719201, 4, 4217480751)),
   (57739, (false, 154973071, 230, 37974609989217), (true, 34144592779, 131, 6306667906980540))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert285

#print axioms Rank2Cert285.on_curve
#print axioms Rank2Cert285.indep
#print axioms Rank2Cert285.count
