/-
  bsd/Rank2Cert887.lean — T39 cycle 2120 (goal G875): rank ≥ 2 for 2 of the 6 congruent curves in 178001–178200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert887
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (178035, (true, 37445265, 4, 228473098425), (true, 192099765, 1, 2662502742900)),
   (178145, (true, 30961601, 10, 140906246151), (true, 1728238890625, 122, 2271983377627494375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert887

#print axioms Rank2Cert887.on_curve
#print axioms Rank2Cert887.indep
#print axioms Rank2Cert887.count
