/-
  bsd/Rank2Cert381.lean — T39 cycle 889 (goal G597): rank ≥ 2 for 2 of the 8 congruent curves in 76801–77000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert381
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (76843, (true, 248768, 1, 118009320), (true, 378223187057521, 38930, 6998296184154336380319)),
   (76994, (false, 7056, 1, 6440280), (true, 1358143609, 56, 49254340195635))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert381

#print axioms Rank2Cert381.on_curve
#print axioms Rank2Cert381.indep
#print axioms Rank2Cert381.count
