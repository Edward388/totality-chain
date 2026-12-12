/-
  bsd/Rank2Cert394.lean — T39 cycle 921 (goal G615): rank ≥ 2 for 1 of the 6 congruent curves in 79401–79600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert394
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (79417, (true, 106709333860441, 32895, 653487092800157323864), (true, 1248955534519225, 59304, 43020917053290929923885))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert394

#print axioms Rank2Cert394.on_curve
#print axioms Rank2Cert394.indep
#print axioms Rank2Cert394.count
