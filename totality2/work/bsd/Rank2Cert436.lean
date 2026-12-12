/-
  bsd/Rank2Cert436.lean — T39 cycle 1022 (goal G670): rank ≥ 2 for 2 of the 6 congruent curves in 87801–88000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert436
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (87841, (true, 354393, 2, 27524523), (false, 659185892, 179, 70251679469418)),
   (87843, (true, 11342961, 10, 24169180959), (false, 1521141887, 204, 129648534011585))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert436

#print axioms Rank2Cert436.on_curve
#print axioms Rank2Cert436.indep
#print axioms Rank2Cert436.count
