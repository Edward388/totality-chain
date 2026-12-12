/-
  bsd/Rank2Cert572.lean — T39 cycle 1328 (goal G786): rank ≥ 2 for 4 of the 11 congruent curves in 115001–115200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert572
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (115010, (true, 1082410, 3, 329329000), (false, 103261914, 163, 31033644291384)),
   (115090, (true, 124855705993225, 10074, 1389005404885326758075), (true, 1019915986, 87, 16940756483216)),
   (115115, (false, 87765860, 29, 382804544850), (true, 1203475, 1, 1314194700)),
   (115185, (true, 18051135, 11, 48738064500), (true, 2582786481025, 3422, 3539812245408799975))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert572

#print axioms Rank2Cert572.on_curve
#print axioms Rank2Cert572.indep
#print axioms Rank2Cert572.count
