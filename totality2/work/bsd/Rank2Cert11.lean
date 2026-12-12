/-
  bsd/Rank2Cert11.lean — T39 cycle 334 (goal G69): rank ≥ 2 for 9 of the 10 congruent curves in 2801–3000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert11
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (2810, (true, 78961, 4, 18239991), (true, 70278010, 89, 558825498000)),
   (2818, (true, 1441602, 17, 1428221760), (true, 280654704699846135409, 283788890, 2765999920143882629428621145577)),
   (2833, (true, 37953532961722225, 3641969, 1039297286285335157349360), (true, 2861477172449257080625, 1003647528, 11274387813303264972410700649175)),
   (2849, (true, 231361, 6, 99752185), (true, 3388, 1, 106722)),
   (2865, (true, 93025, 3, 27260900), (true, 4335, 1, 214200)),
   (2914, (true, 4923522, 41, 1101463104), (true, 53687536, 45, 390994820216)),
   (2929, (true, 243049, 9, 26020540), (true, 122758436161, 6003, 21961577651593060)),
   (2945, (true, 21025, 2, 2525175), (true, 44764, 3, 7632262)),
   (2995, (true, 4205, 1, 191400), (true, 144752781255625, 133342, 1619438675769460960125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert11

#print axioms Rank2Cert11.on_curve
#print axioms Rank2Cert11.indep
#print axioms Rank2Cert11.count
