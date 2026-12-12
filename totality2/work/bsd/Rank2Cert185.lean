/-
  bsd/Rank2Cert185.lean — T39 cycle 545 (goal G259): rank ≥ 2 for 2 of the 4 congruent curves in 37601–37800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert185
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (37705, (true, 346553755611067225, 2968788, 57866870042071064605677475), (true, 72192263576194569721, 27235018, 565489601594610444508279140219)),
   (37706, (true, 47721656250, 1093, 3442038437556000), (false, 48392858538, 2911, 69477850080512496))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert185

#print axioms Rank2Cert185.on_curve
#print axioms Rank2Cert185.indep
#print axioms Rank2Cert185.count
