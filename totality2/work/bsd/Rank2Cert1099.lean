/-
  bsd/Rank2Cert1099.lean — T39 cycle 2554 (goal G896): rank ≥ 2 for 2 of the 3 congruent curves in 220401–220600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1099
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (220515, (true, 13939440, 7, 32879654100), (true, 257725, 1, 67722200)),
   (220539, (false, 170584227, 53, 7778288577312), (true, 42624406275, 251, 8319444881045760))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1099

#print axioms Rank2Cert1099.on_curve
#print axioms Rank2Cert1099.indep
#print axioms Rank2Cert1099.count
