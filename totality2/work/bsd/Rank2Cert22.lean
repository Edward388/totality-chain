/-
  bsd/Rank2Cert22.lean — T39 cycle 352 (goal G80): rank ≥ 2 for 7 of the 10 congruent curves in 5001–5200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert22
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (5002, (true, 12821131402, 351, 1450064355824800), (true, 1050162561, 100, 33993164704191)),
   (5066, (true, 1519817, 2, 1873476891), (true, 17790993, 52, 47882692473)),
   (5073, (false, 938961, 65, 20749049712), (true, 46067457, 71, 260072573040)),
   (5105, (false, 476100, 149, 78201222450), (true, 2177432302591225, 226442, 100868570699082691460475)),
   (5115, (true, 95139, 1, 29302812), (true, 922560, 7, 852791400)),
   (5185, (true, 48841, 3, 3185936), (false, 144, 1, 62196)),
   (5195, (true, 9245, 1, 735300), (true, 1418215721232025, 460042, 33736374203559365351925))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert22

#print axioms Rank2Cert22.on_curve
#print axioms Rank2Cert22.indep
#print axioms Rank2Cert22.count
