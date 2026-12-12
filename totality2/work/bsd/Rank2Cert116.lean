/-
  bsd/Rank2Cert116.lean — T39 cycle 467 (goal G184): rank ≥ 2 for 4 of the 9 congruent curves in 23801–24000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert116
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (23834, (false, 913051098, 1223, 1076849224611504), (true, 21828345066, 445, 3148722307572864)),
   (23874, (true, 179574, 1, 75421080), (false, 244007, 18, 3819048317)),
   (23938, (false, 146882, 17, 2650770240), (true, 32134044704842369, 183040, 5758545250123995783459903)),
   (23970, (true, 66270, 1, 15904800), (true, 32674, 1, 4013632))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert116

#print axioms Rank2Cert116.on_curve
#print axioms Rank2Cert116.indep
#print axioms Rank2Cert116.count
