/-
  bsd/Rank2Cert197.lean — T39 cycle 558 (goal G272): rank ≥ 2 for 2 of the 6 congruent curves in 40001–40200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert197
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (40001, (true, 2007889, 6, 1982744335), (false, 400, 1, 799980)),
   (40137, (false, 764048, 11, 4192262900), (true, 23662358173609, 18225, 95095852552714645648))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert197

#print axioms Rank2Cert197.on_curve
#print axioms Rank2Cert197.indep
#print axioms Rank2Cert197.count
