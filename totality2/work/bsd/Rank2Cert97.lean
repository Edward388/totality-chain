/-
  bsd/Rank2Cert97.lean — T39 cycle 448 (goal G165): rank ≥ 2 for 9 of the 13 congruent curves in 20001–20200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert97
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (20001, (true, 3540177, 7, 6400640016), (false, 1851392, 129, 452870052992)),
   (20002, (false, 400, 1, 399960), (true, 863298, 1, 801907920)),
   (20009, (true, 180625, 3, 5953400), (false, 764048, 21, 7684048756)),
   (20026, (true, 786258, 1, 696958152), (true, 182476, 1, 77477820)),
   (20066, (true, 1825216, 7, 2077504080), (false, 802026463, 568, 181925312293809)),
   (20105, (true, 11435631118921, 23718, 5717879482054899581), (true, 15687025669225, 9352, 61739808909425356725)),
   (20130, (true, 83205, 1, 23287725), (true, 184525, 1, 78792175)),
   (20155, (true, 390625, 2, 238884375), (true, 3553225, 12, 3863995525)),
   (20162, (false, 3600, 1, 1190280), (false, 30717122, 41, 79382323440))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert97

#print axioms Rank2Cert97.on_curve
#print axioms Rank2Cert97.indep
#print axioms Rank2Cert97.count
