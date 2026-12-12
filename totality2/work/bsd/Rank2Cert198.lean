/-
  bsd/Rank2Cert198.lean — T39 cycle 559 (goal G273): rank ≥ 2 for 5 of the 10 congruent curves in 40201–40400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert198
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (40299, (false, 106875, 7, 644601600), (false, 13952631, 50, 372697978653)),
   (40330, (false, 3701776, 29, 64867502232), (true, 27085850, 19, 118869722400)),
   (40345, (true, 6609758193025, 12122, 7514397908463660825), (true, 12165022540015921, 406510, 1122296106267008810852031)),
   (40370, (false, 3148475, 9, 1566910675), (true, 45345520, 23, 269368869000)),
   (40386, (false, 2481354, 31, 61011142920), (true, 384960624, 97, 1209620007000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert198

#print axioms Rank2Cert198.on_curve
#print axioms Rank2Cert198.indep
#print axioms Rank2Cert198.count
