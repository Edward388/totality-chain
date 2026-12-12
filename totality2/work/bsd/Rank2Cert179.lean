/-
  bsd/Rank2Cert179.lean — T39 cycle 538 (goal G252): rank ≥ 2 for 4 of the 9 congruent curves in 36401–36600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert179
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (36411, (true, 1311025, 6, 28055935), (false, 928860351, 878, 854985837190905)),
   (36490, (false, 705600, 13, 5146100400), (false, 51938410, 127, 4225011663600)),
   (36498, (true, 917301, 5, 90233451), (true, 20183394, 5, 90583072272)),
   (36570, (false, 1145814, 11, 4575054384), (true, 5348926, 7, 11656015624))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert179

#print axioms Rank2Cert179.on_curve
#print axioms Rank2Cert179.indep
#print axioms Rank2Cert179.count
