/-
  bsd/Rank2Cert955.lean — T39 cycle 2266 (goal G881): rank ≥ 2 for 4 of the 10 congruent curves in 191601–191800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert955
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (191665, (true, 28429210929025, 10323, 105438825131480001100), (true, 61752328810225, 14964, 348911045724400618825)),
   (191697, (true, 135583645857, 787, 24105782359907820), (true, 86954226255625, 7422, 804840284033498583325)),
   (191730, (true, 247500, 1, 77863500), (true, 4271421, 1, 8819025831)),
   (191771, (true, 983053, 1, 955961748), (true, 125969904, 7, 1409900654700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert955

#print axioms Rank2Cert955.on_curve
#print axioms Rank2Cert955.indep
#print axioms Rank2Cert955.count
