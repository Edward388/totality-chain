/-
  bsd/Rank2Cert535.lean — T39 cycle 1240 (goal G780): rank ≥ 2 for 3 of the 7 congruent curves in 107601–107800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert535
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (107666, (true, 974242, 3, 99676576), (false, 248548642, 157, 41655322495008)),
   (107715, (false, 12396900, 19, 129767350050), (false, 3171955415, 5068, 155816214780589525)),
   (107729, (true, 440657, 1, 283640784), (true, 217824332230129, 23343, 3095904480839057486800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert535

#print axioms Rank2Cert535.on_curve
#print axioms Rank2Cert535.indep
#print axioms Rank2Cert535.count
