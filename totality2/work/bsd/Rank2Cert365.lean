/-
  bsd/Rank2Cert365.lean — T39 cycle 841 (goal G551): rank ≥ 2 for 2 of the 6 congruent curves in 73601–73800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert365
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (73730, (false, 767376, 13, 10894564968), (false, 9476943120, 1447, 15000148470348600)),
   (73770, (false, 17035350, 31, 284029531200), (false, 3129870, 11, 14789071800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert365

#print axioms Rank2Cert365.on_curve
#print axioms Rank2Cert365.indep
#print axioms Rank2Cert365.count
