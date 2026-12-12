/-
  bsd/Rank2Cert252.lean — T39 cycle 620 (goal G333): rank ≥ 2 for 3 of the 6 congruent curves in 51001–51200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert252
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (51017, (false, 419033, 7, 1595314680), (true, 189351171025, 1843, 33212529700542120)),
   (51051, (true, 77077, 1, 16032016), (true, 1042899, 1, 1063756980)),
   (51179, (true, 58621, 1, 6921060), (true, 3476229736225, 7974, 2279192872935820105))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert252

#print axioms Rank2Cert252.on_curve
#print axioms Rank2Cert252.indep
#print axioms Rank2Cert252.count
