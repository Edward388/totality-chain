/-
  bsd/Rank2Cert599.lean — T39 cycle 1382 (goal G815): rank ≥ 2 for 4 of the 10 congruent curves in 120401–120600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert599
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (120530, (false, 2238016, 5, 3018422352), (false, 5345803280, 521, 2359939205177400)),
   (120554, (false, 1914703, 4, 322823319), (true, 548381502, 67, 2076207100344)),
   (120594, (true, 237606, 1, 99794520), (true, 7999402, 1, 22622308856)),
   (120595, (true, 525625, 2, 151369125), (true, 2725625, 2, 4428829125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert599

#print axioms Rank2Cert599.on_curve
#print axioms Rank2Cert599.indep
#print axioms Rank2Cert599.count
