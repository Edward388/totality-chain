/-
  bsd/Rank2Cert938.lean — T39 cycle 2230 (goal G880): rank ≥ 2 for 2 of the 4 congruent curves in 188201–188400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert938
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (188354, (true, 272322, 1, 102635136), (true, 40201386041025889, 128472, 8036354760196533998733935)),
   (188355, (false, 20880, 11, 3293271900), (true, 3404486265625, 4248, 357742534702191875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert938

#print axioms Rank2Cert938.on_curve
#print axioms Rank2Cert938.indep
#print axioms Rank2Cert938.count
