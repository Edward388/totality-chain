/-
  bsd/Rank2Cert48.lean — T39 cycle 388 (goal G109): rank ≥ 2 for 5 of the 7 congruent curves in 10201–10400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert48
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (10329, (false, 1115136, 29, 9097244640), (true, 45177, 1, 9347976)),
   (10346, (false, 1251362, 11, 39733512), (false, 360703, 32, 6359096961)),
   (10355, (true, 59405, 1, 14257200), (true, 671457330625, 82, 550208920189266375)),
   (10370, (true, 93025, 2, 25395825), (false, 2608786, 29, 13441218912)),
   (10385, (true, 139159, 1, 51767148), (true, 290544467983225, 44511, 4940003056640375095300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert48

#print axioms Rank2Cert48.on_curve
#print axioms Rank2Cert48.indep
#print axioms Rank2Cert48.count
