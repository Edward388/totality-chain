/-
  bsd/Rank2Cert67.lean — T39 cycle 414 (goal G130): rank ≥ 2 for 5 of the 8 congruent curves in 14001–14200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert67
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (14035, (true, 53235, 1, 11848200), (false, 3428915, 17, 4012159200)),
   (14091, (true, 226043125, 107, 2380469191100), (true, 2578653, 13, 1588450248)),
   (14154, (true, 4769898, 1, 10417457232), (true, 53913589249, 1712, 7995348117332225)),
   (14170, (true, 16250, 1, 1014000), (true, 727481055625, 1802, 619244403491701125)),
   (14186, (true, 1116225, 4, 1154670495), (true, 49916802485869225, 1366676, 9451551419619485818276245))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert67

#print axioms Rank2Cert67.on_curve
#print axioms Rank2Cert67.indep
#print axioms Rank2Cert67.count
