/-
  bsd/Rank2Cert106.lean — T39 cycle 457 (goal G174): rank ≥ 2 for 2 of the 5 congruent curves in 21801–22000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert106
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (21835, (false, 14170475, 27, 27293957900), (true, 37073577025, 476, 7074488131026975)),
   (21945, (true, 43120, 1, 7707700), (true, 69935580, 23, 576739899450))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert106

#print axioms Rank2Cert106.on_curve
#print axioms Rank2Cert106.indep
#print axioms Rank2Cert106.count
