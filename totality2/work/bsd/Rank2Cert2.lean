/-
  bsd/Rank2Cert2.lean — T39 cycle 318 (goal G47): rank ≥ 2 for the 17 congruent curves in 1001–1200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 1200, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert2
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (1003, (true, 67473, 4, 17023545), (true, 327019123, 453, 4595449112000)),
   (1057, (true, 70225, 7, 12567360), (false, 776223, 44, 1668168495)),
   (1073, (true, 21025, 3, 2708020), (true, 2027610841, 95, 91300247263764)),
   (1081, (true, 1369, 1, 31080), (true, 7316208, 11, 19786074852)),
   (1105, (true, 7225, 1, 606900), (true, 142129, 11, 18172908)),
   (1113, (true, 811801, 5, 731002924), (true, 19663, 1, 2752820)),
   (1122, (true, 2178, 1, 87120), (true, 166617, 8, 61370595)),
   (1131, (true, 48841, 6, 5961475), (true, 10933, 1, 1137032)),
   (1145, (true, 555025, 22, 22808175), (false, 2704, 5, 1481844)),
   (1146, (true, 5202, 1, 365976), (true, 2028, 1, 75348)),
   (1154, (true, 665858, 1, 543340128), (true, 511826960229649, 456012, 10227787487748920482055)),
   (1155, (true, 2205, 1, 88200), (true, 2475, 1, 108900)),
   (1169, (true, 12943, 1, 1466472), (true, 6080368, 57, 11708316172)),
   (1178, (true, 1900, 1, 64980), (false, 6935599, 100, 25076325351)),
   (1185, (true, 15625, 1, 1947500), (true, 93615, 7, 22467600)),
   (1186, (true, 206082, 7, 89756736), (true, 13098573601, 1972, 1403114792702415)),
   (1195, (true, 3645, 1, 207900), (true, 4184149225, 418, 270314500063725))]

theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 17 := rfl

end Rank2Cert2

#print axioms Rank2Cert2.on_curve
#print axioms Rank2Cert2.indep
#print axioms Rank2Cert2.count
