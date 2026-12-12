/-
  bsd/Rank2Cert105.lean — T39 cycle 456 (goal G173): rank ≥ 2 for 6 of the 9 congruent curves in 21601–21800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert105
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (21641, (true, 347633, 4, 18225207), (true, 1425591049, 208, 40590033629595)),
   (21714, (true, 99372, 1, 30568356), (true, 874764, 1, 817904340)),
   (21715, (true, 123725, 1, 42844200), (true, 133456510489, 598, 48671329657235637)),
   (21754, (true, 2035897, 6, 2681398259), (true, 1349428399201, 3312, 1542857975609628655)),
   (21755, (true, 1050625, 2, 1073190375), (false, 324900, 113, 158339960850)),
   (21777, (true, 26775, 1, 2548980), (true, 152841120601, 655, 59641340992944724))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert105

#print axioms Rank2Cert105.on_curve
#print axioms Rank2Cert105.indep
#print axioms Rank2Cert105.count
