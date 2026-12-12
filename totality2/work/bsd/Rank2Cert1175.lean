/-
  bsd/Rank2Cert1175.lean — T39 cycle 2718 (goal G903): rank ≥ 2 for 2 of the 8 congruent curves in 235601–235800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1175
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (235761, (false, 229837961, 43, 5615546374520), (true, 1403925961, 43, 50003640957160)),
   (235770, (true, 1854405, 1, 2504771325), (false, 8568150, 11, 79650669600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1175

#print axioms Rank2Cert1175.on_curve
#print axioms Rank2Cert1175.indep
#print axioms Rank2Cert1175.count
