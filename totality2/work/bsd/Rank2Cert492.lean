/-
  bsd/Rank2Cert492.lean — T39 cycle 1146 (goal G760): rank ≥ 2 for 2 of the 9 congruent curves in 99001–99200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert492
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (99065, (true, 2275794216931225, 47307, 108051019485769565319700), (true, 295252614180825625, 636608, 158941735158493047867679875)),
   (99138, (false, 42608942, 21, 63924720560), (true, 230338, 1, 99784160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert492

#print axioms Rank2Cert492.on_curve
#print axioms Rank2Cert492.indep
#print axioms Rank2Cert492.count
