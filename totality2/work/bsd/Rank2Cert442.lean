/-
  bsd/Rank2Cert442.lean — T39 cycle 1034 (goal G688): rank ≥ 2 for 3 of the 10 congruent curves in 89001–89200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert442
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (89059, (true, 242984243, 43, 2785192471068), (true, 19325528158561, 10136, 74831245108883472495)),
   (89162, (false, 132971498, 73, 5260114099680), (true, 388908905189625769, 1743360, 173961728706935837724775147)),
   (89194, (false, 60543, 4, 350829759), (false, 431822447, 302, 168806587619943))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert442

#print axioms Rank2Cert442.on_curve
#print axioms Rank2Cert442.indep
#print axioms Rank2Cert442.count
