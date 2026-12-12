/-
  bsd/Rank2Cert292.lean — T39 cycle 663 (goal G375): rank ≥ 2 for 3 of the 7 congruent curves in 59001–59200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert292
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (59010, (true, 59290, 1, 1401400), (false, 2822414, 13, 16069178384)),
   (59185, (false, 11027456, 15, 24789815072), (false, 26435225, 23, 86252561100)),
   (59187, (true, 4302677881, 250, 144145209438971), (true, 1546054300090609, 10800, 60790089787338654516023))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert292

#print axioms Rank2Cert292.on_curve
#print axioms Rank2Cert292.indep
#print axioms Rank2Cert292.count
