/-
  bsd/Rank2Cert388.lean — T39 cycle 907 (goal G605): rank ≥ 2 for 2 of the 3 congruent curves in 78201–78400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert388
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (78329, (false, 976144, 5, 1677212004), (true, 10919672540634169, 333915, 684939957624809280264572)),
   (78385, (true, 16114017481, 114, 2041437941914429), (true, 65891289849025, 21714, 442804115564169395975))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert388

#print axioms Rank2Cert388.on_curve
#print axioms Rank2Cert388.indep
#print axioms Rank2Cert388.count
