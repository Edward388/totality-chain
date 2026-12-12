/-
  bsd/Rank2Cert283.lean — T39 cycle 653 (goal G365): rank ≥ 2 for 2 of the 5 congruent curves in 57201–57400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert283
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (57226, (false, 179114, 17, 6998911920), (true, 69778942, 21, 543432825944)),
   (57387, (true, 108288, 1, 30219120), (false, 210286725, 149, 18221923389780))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert283

#print axioms Rank2Cert283.on_curve
#print axioms Rank2Cert283.indep
#print axioms Rank2Cert283.count
