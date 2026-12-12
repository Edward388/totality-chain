/-
  bsd/Rank2Cert761.lean — T39 cycle 1714 (goal G848): rank ≥ 2 for 2 of the 3 congruent curves in 152801–153000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert761
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (152859, (true, 16443261, 5, 64852221384), (true, 86634268, 9, 798092632162)),
   (152930, (true, 77290289, 20, 415324631337), (true, 1845840152689, 206, 2507774310837854487))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert761

#print axioms Rank2Cert761.on_curve
#print axioms Rank2Cert761.indep
#print axioms Rank2Cert761.count
