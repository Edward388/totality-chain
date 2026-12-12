/-
  bsd/Rank2Cert552.lean — T39 cycle 1278 (goal G782): rank ≥ 2 for 3 of the 8 congruent curves in 111001–111200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert552
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (111106, (true, 206286565937, 704, 90293053576966569), (true, 27645755797676641, 217042, 4513534718436718751266575)),
   (111155, (false, 996611, 9, 8933051512), (false, 1152020525, 1299, 6366037925242900)),
   (111162, (true, 4051884, 5, 5935460652), (true, 8409900, 1, 24386434380))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert552

#print axioms Rank2Cert552.on_curve
#print axioms Rank2Cert552.indep
#print axioms Rank2Cert552.count
