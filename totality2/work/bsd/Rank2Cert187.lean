/-
  bsd/Rank2Cert187.lean — T39 cycle 547 (goal G261): rank ≥ 2 for 3 of the 6 congruent curves in 38001–38200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert187
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (38049, (true, 1329409, 4, 1362644225), (true, 72897, 1, 16788024)),
   (38090, (true, 2146225, 6, 2418795575), (true, 3146313226225, 1876, 5575815405172996425)),
   (38114, (true, 166617, 2, 27437949), (true, 36187577, 26, 152860715379))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert187

#print axioms Rank2Cert187.on_curve
#print axioms Rank2Cert187.indep
#print axioms Rank2Cert187.count
