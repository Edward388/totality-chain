/-
  bsd/Rank2Cert152.lean — T39 cycle 507 (goal G223): rank ≥ 2 for 3 of the 8 congruent curves in 31001–31200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert152
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (31065, (true, 297025, 3, 54652600), (true, 15210735, 17, 47887985700)),
   (31098, (true, 3330625, 4, 6010179425), (true, 32850, 1, 1918440)),
   (31146, (false, 3716756, 967, 56148382459700), (true, 5575134, 11, 9700733160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert152

#print axioms Rank2Cert152.on_curve
#print axioms Rank2Cert152.indep
#print axioms Rank2Cert152.count
