/-
  bsd/Rank2Cert294.lean — T39 cycle 665 (goal G377): rank ≥ 2 for 3 of the 6 congruent curves in 59401–59600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert294
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (59449, (true, 2157961, 6, 406288675), (true, 193390547559049, 53118, 1338518396598490195165)),
   (59451, (true, 320572, 1, 178356374), (false, 1478979, 5, 178876944)),
   (59595, (true, 2721505, 6, 2762327575), (true, 13638285930025, 12784, 35256510076572485675))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert294

#print axioms Rank2Cert294.on_curve
#print axioms Rank2Cert294.indep
#print axioms Rank2Cert294.count
