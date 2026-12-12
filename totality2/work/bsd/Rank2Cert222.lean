/-
  bsd/Rank2Cert222.lean — T39 cycle 587 (goal G301): rank ≥ 2 for 4 of the 6 congruent curves in 45001–45200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert222
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (45066, (true, 94192, 1, 25384744), (true, 79402, 1, 18421264)),
   (45105, (true, 235225, 1, 111967100), (false, 33621047295, 2834, 66138070985684775)),
   (45115, (true, 1661521, 4, 1929025881), (true, 27785835, 23, 75006162000)),
   (45195, (false, 136207725, 59, 918829198800), (true, 57771, 1, 8649144))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert222

#print axioms Rank2Cert222.on_curve
#print axioms Rank2Cert222.indep
#print axioms Rank2Cert222.count
