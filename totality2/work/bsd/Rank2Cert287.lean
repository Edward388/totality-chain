/-
  bsd/Rank2Cert287.lean — T39 cycle 658 (goal G370): rank ≥ 2 for 2 of the 3 congruent curves in 58001–58200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert287
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (58123, (true, 77077, 1, 14054040), (true, 3771297, 8, 1205333745)),
   (58145, (false, 44100, 1, 7957950), (true, 27602652545, 113, 4584258149530800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert287

#print axioms Rank2Cert287.on_curve
#print axioms Rank2Cert287.indep
#print axioms Rank2Cert287.count
