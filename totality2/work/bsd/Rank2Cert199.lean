/-
  bsd/Rank2Cert199.lean — T39 cycle 560 (goal G274): rank ≥ 2 for 3 of the 9 congruent curves in 40401–40600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert199
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (40467, (true, 189525, 1, 80605980), (false, 855985823, 184, 31297411628945)),
   (40506, (true, 62694, 1, 11981520), (false, 589667508, 787, 609049274715684)),
   (40593, (true, 6559168, 1, 16798279960), (true, 1005578959048225, 103342, 28772313759306440574985))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert199

#print axioms Rank2Cert199.on_curve
#print axioms Rank2Cert199.indep
#print axioms Rank2Cert199.count
