/-
  bsd/Rank2Cert982.lean — T39 cycle 2320 (goal G884): rank ≥ 2 for 1 of the 4 congruent curves in 197001–197200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert982
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (197169, (false, 32594303, 64, 4606970572351), (true, 10737162651121, 6853, 17810442987983153180))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert982

#print axioms Rank2Cert982.on_curve
#print axioms Rank2Cert982.indep
#print axioms Rank2Cert982.count
