/-
  bsd/Rank2Cert59.lean — T39 cycle 400 (goal G120): rank ≥ 2 for 6 of the 7 congruent curves in 12401–12600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert59
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (12426, (true, 16758, 1, 1455552), (false, 365030100, 383, 34119690178860)),
   (12435, (true, 687241, 6, 432274589), (true, 2851440, 11, 4090083300)),
   (12505, (false, 4900, 1, 805350), (true, 152561, 2, 56295009)),
   (12545, (true, 5154502145, 448, 322912632353025), (true, 1376481900738961, 19943, 51068476830739562459784)),
   (12570, (true, 5266830, 13, 11060343000), (false, 23105840895, 3214, 19422295737840225)),
   (12595, (true, 1311025, 8, 1183855575), (true, 50197225, 62, 93921487725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert59

#print axioms Rank2Cert59.on_curve
#print axioms Rank2Cert59.indep
#print axioms Rank2Cert59.count
