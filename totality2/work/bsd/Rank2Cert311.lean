/-
  bsd/Rank2Cert311.lean — T39 cycle 684 (goal G396): rank ≥ 2 for 2 of the 5 congruent curves in 62801–63000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert311
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (62835, (true, 24090939, 17, 77701308588), (false, 21814365, 101, 2992016619900)),
   (62930, (true, 8026445, 1, 22739007375), (true, 6827905, 6, 16830785825))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert311

#print axioms Rank2Cert311.on_curve
#print axioms Rank2Cert311.indep
#print axioms Rank2Cert311.count
