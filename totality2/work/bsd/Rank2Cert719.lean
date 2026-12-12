/-
  bsd/Rank2Cert719.lean — T39 cycle 1630 (goal G844): rank ≥ 2 for 3 of the 8 congruent curves in 144401–144600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert719
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (144449, (true, 75181888221001, 15345, 581355073025556035876), (true, 25672050625, 101, 4106523019470300)),
   (144571, (false, 204687, 2, 244691937), (false, 193819, 17, 18393845280)),
   (144578, (true, 185150, 1, 49768320), (false, 33179202, 97, 7833384263040))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert719

#print axioms Rank2Cert719.on_curve
#print axioms Rank2Cert719.indep
#print axioms Rank2Cert719.count
