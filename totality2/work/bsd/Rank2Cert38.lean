/-
  bsd/Rank2Cert38.lean — T39 cycle 378 (goal G99): rank ≥ 2 for 5 of the 7 congruent curves in 8201–8400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert38
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (8234, (true, 576738, 7, 312976488), (false, 5059103, 36, 21133491281)),
   (8241, (true, 1413721, 13, 288594080), (false, 6959504, 665, 9614164689044)),
   (8313, (true, 4065057, 19, 5528477520), (true, 160429888369, 1595, 63697336123153528)),
   (8385, (true, 42025, 1, 8441900), (true, 1081665, 1, 1124931600)),
   (8393, (false, 2140369, 25, 7006441596), (true, 102487, 3, 22174460))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert38

#print axioms Rank2Cert38.on_curve
#print axioms Rank2Cert38.indep
#print axioms Rank2Cert38.count
