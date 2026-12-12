/-
  bsd/Rank2Cert856.lean — T39 cycle 2052 (goal G871): rank ≥ 2 for 3 of the 9 congruent curves in 171801–172000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert856
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (171930, (false, 4068020, 7, 14879527300), (true, 845680, 1, 761453000)),
   (171969, (true, 1705953, 1, 2216831688), (false, 40602639, 16, 108426229065)),
   (171995, (true, 3553225, 2, 6571081725), (true, 3208005, 1, 5737563000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert856

#print axioms Rank2Cert856.on_curve
#print axioms Rank2Cert856.indep
#print axioms Rank2Cert856.count
