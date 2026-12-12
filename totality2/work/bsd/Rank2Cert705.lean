/-
  bsd/Rank2Cert705.lean — T39 cycle 1602 (goal G842): rank ≥ 2 for 2 of the 5 congruent curves in 141601–141800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert705
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (141666, (true, 212268, 1, 72830268), (false, 18354350, 19, 204503173840)),
   (141729, (false, 5000975, 16, 80363887415), (true, 297527625065543041, 1229877, 112534770574879170407384300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert705

#print axioms Rank2Cert705.on_curve
#print axioms Rank2Cert705.indep
#print axioms Rank2Cert705.count
