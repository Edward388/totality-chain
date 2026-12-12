/-
  bsd/Rank2Cert976.lean — T39 cycle 2308 (goal G883): rank ≥ 2 for 3 of the 9 congruent curves in 195801–196000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert976
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (195843, (false, 8045568, 7, 14836111200), (true, 395413225, 4, 7862545086965)),
   (195891, (false, 112659, 1, 53788680), (true, 1924341, 1, 2655590580)),
   (195915, (true, 221305584, 11, 3273275566548), (true, 17072308378225, 2534, 70348705329393987425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert976

#print axioms Rank2Cert976.on_curve
#print axioms Rank2Cert976.indep
#print axioms Rank2Cert976.count
