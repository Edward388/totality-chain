/-
  bsd/Rank2Cert5.lean — T39 cycle 327 (goal G62): rank ≥ 2 for 12 of the 13 congruent curves in 1601–1800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert5
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (1610, (true, 259210, 9, 114052400), (true, 7406, 1, 622104)),
   (1633, (false, 947807, 36, 1842223985), (false, 2083823, 41, 2579509800)),
   (1635, (true, 11881, 2, 1081171), (true, 507840, 11, 333311400)),
   (1649, (true, 351649, 7, 202948320), (true, 2719201, 40, 1084961199)),
   (1651, (true, 3757, 1, 206856), (true, 11672943731761, 31842, 39469201001105229055)),
   (1659, (true, 917427, 13, 836693424), (true, 174748, 3, 72782542)),
   (1705, (true, 7225, 2, 202725), (true, 3100, 1, 144150)),
   (1731, (true, 332929, 4, 191434175), (false, 839523, 79, 9868524624)),
   (1745, (true, 121801, 6, 36418499), (true, 6662781836998225, 567112, 541922557927502671604775)),
   (1770, (true, 3645, 1, 192375), (true, 20886, 1, 3007584)),
   (1785, (true, 7225, 2, 93925), (true, 4335, 1, 260100)),
   (1794, (true, 2028, 1, 42588), (true, 2238912, 11, 3334299696))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 12 := rfl

end Rank2Cert5

#print axioms Rank2Cert5.on_curve
#print axioms Rank2Cert5.indep
#print axioms Rank2Cert5.count
