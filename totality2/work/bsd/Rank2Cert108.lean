/-
  bsd/Rank2Cert108.lean — T39 cycle 459 (goal G176): rank ≥ 2 for 7 of the 12 congruent curves in 22201–22400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert108
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (22219, (false, 24531083, 943, 97860159811176), (true, 38421650275, 1299, 1646357020501240)),
   (22265, (false, 3254416, 13, 3407281548), (true, 46104603065, 1189, 7233427748878500)),
   (22274, (false, 6727, 2, 7286643), (true, 65744893, 27, 516566107513)),
   (22321, (true, 1723969, 8, 1267117215), (true, 173417, 2, 61909869)),
   (22330, (true, 1854405, 1, 2525081475), (true, 31581, 1, 3968679)),
   (22345, (true, 93025, 2, 7864425), (true, 58331727025441, 18422, 441729091152214615689)),
   (22386, (true, 70602, 1, 17791704), (true, 172302, 1, 70915104))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert108

#print axioms Rank2Cert108.on_curve
#print axioms Rank2Cert108.indep
#print axioms Rank2Cert108.count
