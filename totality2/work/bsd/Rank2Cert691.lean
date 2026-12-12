/-
  bsd/Rank2Cert691.lean — T39 cycle 1574 (goal G841): rank ≥ 2 for 2 of the 5 congruent curves in 138801–139000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert691
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (138827, (false, 780868127, 174, 115407491624425), (true, 447951849106129, 47730, 6714126722289129060367)),
   (138890, (true, 140524, 1, 8009868), (true, 19016965, 9, 66861920125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert691

#print axioms Rank2Cert691.on_curve
#print axioms Rank2Cert691.indep
#print axioms Rank2Cert691.count
