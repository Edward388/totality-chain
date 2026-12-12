/-
  bsd/Rank2Cert170.lean — T39 cycle 528 (goal G242): rank ≥ 2 for 3 of the 11 congruent curves in 34601–34800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert170
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (34611, (false, 447564432, 143, 11599253920548), (false, 1555274475, 1757, 4213230094313640)),
   (34689, (true, 23571904, 25, 44915533208), (false, 1922031, 14, 9041534865)),
   (34697, (false, 16900, 1, 3939390), (true, 232713, 2, 90111645))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert170

#print axioms Rank2Cert170.on_curve
#print axioms Rank2Cert170.indep
#print axioms Rank2Cert170.count
