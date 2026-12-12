/-
  bsd/Rank2Cert174.lean — T39 cycle 533 (goal G247): rank ≥ 2 for 2 of the 6 congruent curves in 35401–35600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert174
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (35409, (true, 45177, 1, 5963364), (true, 5446235036089, 11361, 6912544832056281340)),
   (35483, (true, 694453, 3, 513895220), (true, 43540252, 9, 286673889950))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert174

#print axioms Rank2Cert174.on_curve
#print axioms Rank2Cert174.indep
#print axioms Rank2Cert174.count
