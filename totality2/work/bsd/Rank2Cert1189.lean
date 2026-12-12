/-
  bsd/Rank2Cert1189.lean — T39 cycle 2746 (goal G905): rank ≥ 2 for 2 of the 6 congruent curves in 238401–238600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1189
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (238418, (true, 255600, 1, 46578840), (true, 8588377, 6, 886505795)),
   (238441, (false, 195223, 1, 60488736), (false, 48172649, 17, 341992342440))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1189

#print axioms Rank2Cert1189.on_curve
#print axioms Rank2Cert1189.indep
#print axioms Rank2Cert1189.count
