/-
  bsd/Rank2Cert712.lean — T39 cycle 1616 (goal G843): rank ≥ 2 for 2 of the 9 congruent curves in 143001–143200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert712
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (143041, (true, 65369737, 13, 491057464344), (true, 34394483231761, 12727, 149078844119063735280)),
   (143065, (false, 260, 1, 2306850), (false, 10244585, 23, 240005079600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert712

#print axioms Rank2Cert712.on_curve
#print axioms Rank2Cert712.indep
#print axioms Rank2Cert712.count
