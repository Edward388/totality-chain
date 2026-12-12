/-
  bsd/Rank2Cert881.lean — T39 cycle 2108 (goal G874): rank ≥ 2 for 2 of the 8 congruent curves in 176801–177000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert881
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (176930, (true, 43280770, 7, 278965190400), (true, 64946427140200321, 13366, 16551328001714489616478431)),
   (176946, (false, 26411, 3, 258771205), (true, 71498039382, 629, 3883866232382136))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert881

#print axioms Rank2Cert881.on_curve
#print axioms Rank2Cert881.indep
#print axioms Rank2Cert881.count
