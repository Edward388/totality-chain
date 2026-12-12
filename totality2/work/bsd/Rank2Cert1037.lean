/-
  bsd/Rank2Cert1037.lean — T39 cycle 2430 (goal G890): rank ≥ 2 for 2 of the 7 congruent curves in 208001–208200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1037
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (208034, (true, 3330225, 4, 193071255), (true, 58353209, 10, 416466265677)),
   (208162, (false, 67302674, 125, 26677470028176), (true, 24206692225, 268, 2961967087217985))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1037

#print axioms Rank2Cert1037.on_curve
#print axioms Rank2Cert1037.indep
#print axioms Rank2Cert1037.count
