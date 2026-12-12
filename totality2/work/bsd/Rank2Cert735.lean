/-
  bsd/Rank2Cert735.lean — T39 cycle 1662 (goal G845): rank ≥ 2 for 3 of the 10 congruent curves in 147601–147800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert735
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (147611, (false, 6284288, 93, 3200423112224), (false, 473686283, 71, 12489706172664)),
   (147730, (true, 148720, 1, 6606600), (true, 1060970, 1, 1082189400)),
   (147777, (false, 203391, 5, 1663617852), (false, 2376037377, 5107, 187873321282976700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert735

#print axioms Rank2Cert735.on_curve
#print axioms Rank2Cert735.indep
#print axioms Rank2Cert735.count
