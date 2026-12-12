/-
  bsd/Rank2Cert987.lean — T39 cycle 2330 (goal G885): rank ≥ 2 for 3 of the 7 congruent curves in 198001–198200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert987
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (198011, (false, 14623499, 71, 3816673882560), (false, 1643543, 6, 8892437741)),
   (198105, (false, 1150976, 11, 25686960832), (true, 7498533339025, 4922, 15776917480982486575)),
   (198170, (true, 541205, 1, 370495125), (false, 106875, 1, 54556125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert987

#print axioms Rank2Cert987.on_curve
#print axioms Rank2Cert987.indep
#print axioms Rank2Cert987.count
