/-
  bsd/Rank2Cert98.lean — T39 cycle 449 (goal G166): rank ≥ 2 for 3 of the 12 congruent curves in 20201–20400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert98
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (20235, (true, 21660, 1, 1137150), (true, 1767475, 1, 2349640700)),
   (20306, (true, 2903758, 1, 4948003632), (false, 719652947, 329, 55712632169727)),
   (20355, (true, 23805, 1, 1904400), (false, 2671680, 1741, 100846508855400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert98

#print axioms Rank2Cert98.on_curve
#print axioms Rank2Cert98.indep
#print axioms Rank2Cert98.count
