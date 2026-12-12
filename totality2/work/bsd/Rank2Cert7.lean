/-
  bsd/Rank2Cert7.lean — T39 cycle 329 (goal G64): rank ≥ 2 for 9 of the 9 congruent curves in 2001–2200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert7
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (2035, (true, 34225, 4, 1950825), (true, 6875, 1, 544500)),
   (2059, (true, 867941, 7, 803121360), (true, 5188941, 7, 11817782460)),
   (2113, (true, 14938225, 71, 40479907440), (true, 44562899683540225, 3282528, 8086756610683950023697535)),
   (2130, (true, 2205, 1, 26775), (true, 3750, 1, 189000)),
   (2139, (true, 2883, 1, 103788), (true, 3182832, 19, 5508686484)),
   (2145, (true, 4225, 1, 236600), (true, 18876, 1, 2576574)),
   (2154, (true, 2178, 1, 15048), (true, 5312886, 47, 5447938320)),
   (2170, (true, 2205, 1, 18375), (true, 2366, 1, 45864)),
   (2195, (true, 2645, 1, 75900), (true, 59031991225, 3322, 13079567697512475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert7

#print axioms Rank2Cert7.on_curve
#print axioms Rank2Cert7.indep
#print axioms Rank2Cert7.count
