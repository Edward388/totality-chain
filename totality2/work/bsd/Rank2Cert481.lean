/-
  bsd/Rank2Cert481.lean — T39 cycle 1122 (goal G741): rank ≥ 2 for 4 of the 9 congruent curves in 96801–97000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert481
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (96866, (true, 160333173, 23, 1923706187403), (true, 39424462, 13, 225192526944)),
   (96882, (true, 396707449, 30, 7708208473043), (true, 3123183166009, 4520, 4269477741201736723)),
   (96889, (false, 84100, 1, 13952190), (true, 1686177, 4, 861345009)),
   (96985, (true, 107100, 1, 14869050), (true, 115222464, 19, 1178336696712))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert481

#print axioms Rank2Cert481.on_curve
#print axioms Rank2Cert481.indep
#print axioms Rank2Cert481.count
