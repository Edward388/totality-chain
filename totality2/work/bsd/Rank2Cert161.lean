/-
  bsd/Rank2Cert161.lean — T39 cycle 516 (goal G232): rank ≥ 2 for 6 of the 9 congruent curves in 32801–33000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert161
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (32809, (true, 16762056034201, 21750, 25917663917164864949), (false, 33297327, 352, 23456782289703)),
   (32819, (true, 1940317, 7, 1512328824), (true, 2360113561, 66, 114446139678325)),
   (32857, (true, 2770288, 3, 4584573260), (true, 18682320513025, 19551, 59781208827072175820)),
   (32882, (true, 2894418, 7, 4090777440), (true, 24752889, 10, 122059808787)),
   (32929, (true, 377417, 1, 230979204), (false, 2885648, 13, 8083169316)),
   (32970, (true, 255150, 1, 127801800), (false, 530670, 43, 44407024200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert161

#print axioms Rank2Cert161.on_curve
#print axioms Rank2Cert161.indep
#print axioms Rank2Cert161.count
