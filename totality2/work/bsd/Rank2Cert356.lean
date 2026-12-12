/-
  bsd/Rank2Cert356.lean — T39 cycle 812 (goal G523): rank ≥ 2 for 4 of the 6 congruent curves in 71801–72000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert356
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (71810, (true, 33745690, 1, 196031781000), (true, 2398454, 1, 3712806792)),
   (71890, (true, 1221025, 4, 452712975), (true, 87374, 1, 14678832)),
   (71929, (false, 451094927, 168, 42039892706057), (true, 104142025, 19, 1029203926140)),
   (71953, (true, 8195068, 9, 16492574350), (true, 14375281257035521, 333150, 1433121006134894121326681))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert356

#print axioms Rank2Cert356.on_curve
#print axioms Rank2Cert356.indep
#print axioms Rank2Cert356.count
