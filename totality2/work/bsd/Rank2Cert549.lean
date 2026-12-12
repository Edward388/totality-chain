/-
  bsd/Rank2Cert549.lean — T39 cycle 1272 (goal G782): rank ≥ 2 for 3 of the 7 congruent curves in 110401–110600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert549
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (110409, (true, 3751969, 5, 4922583328), (false, 2571139679, 263, 364632230459420)),
   (110505, (true, 194775, 1, 70786800), (true, 415070943734440009, 23765, 267413601942236150486995652)),
   (110523, (true, 8593648, 1, 25190130700), (true, 207137896203, 683, 91306442142557460))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert549

#print axioms Rank2Cert549.on_curve
#print axioms Rank2Cert549.indep
#print axioms Rank2Cert549.count
