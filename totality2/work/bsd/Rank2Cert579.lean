/-
  bsd/Rank2Cert579.lean — T39 cycle 1342 (goal G797): rank ≥ 2 for 2 of the 4 congruent curves in 116401–116600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert579
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (116410, (false, 5372890, 47, 595929879600), (true, 38717966, 11, 224409330936)),
   (116466, (false, 130921367, 34, 359306514197), (true, 1662766, 1, 2138842160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert579

#print axioms Rank2Cert579.on_curve
#print axioms Rank2Cert579.indep
#print axioms Rank2Cert579.count
